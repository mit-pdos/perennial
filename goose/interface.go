package goose

import (
	"fmt"
	"go/ast"
	"go/token"
	"strings"
	"sync"

	"github.com/pkg/errors"

	"github.com/mit-pdos/perennial/goose/declfilter"
	"github.com/mit-pdos/perennial/goose/glang"
	"github.com/mit-pdos/perennial/goose/util"
	"golang.org/x/tools/go/packages"
)

type errorCatcher struct {
	errs []error
}

func (e *errorCatcher) do(f func()) {
	defer func() {
		if r := recover(); r != nil {
			if gooseErr, ok := r.(gooseError); ok {
				e.errs = append(e.errs, gooseErr.err)
			} else {
				// r is an error from a non-goose error, indicating a bug
				panic(r)
			}
		}
	}()
	f()
}

// Decls converts an entire package (possibly multiple files) to a list of decls
func (ctx *Ctx) files(fs []*ast.File) (preDecls []glang.Decl, sortedDecls []glang.Decl, errs []error) {
	var e errorCatcher
	// Collect imports from every file before translating declarations. The
	// names of the imports in the Assumptions class are package-wide, so we
	// need the full import set before deciding how to disambiguate packages
	// with the same Go package name.
	for _, f := range fs {
		for _, d := range f.Decls {
			if d, ok := d.(*ast.GenDecl); ok && d.Tok == token.IMPORT {
				e.do(func() { ctx.imports(d.Specs) })
			}
		}
	}
	e.do(func() { ctx.finalizeImports() })
	for _, f := range fs {
		for _, d := range f.Decls {
			e.do(func() { ctx.decl(d) })
		}
	}
	e.do(func() { ctx.finalExtraDecls() })
	ctx.referencedImports()
	return ctx.out.preHeaderDecls(), ctx.out.decls(), e.errs
}

type MultipleErrors []error

func (es MultipleErrors) Error() string {
	var errs []string
	for _, e := range es {
		errs = append(errs, e.Error())
	}
	errs = append(errs, fmt.Sprintf("%d errors", len(es)))
	return strings.Join(errs, "\n\n")
}

func pkgErrors(errors []packages.Error) error {
	var errs []error
	for _, err := range errors {
		errs = append(errs, err)
	}
	return MultipleErrors(errs)
}

// translatePackage translates an entire package to a Lean file (with chunks for
// a large package, see leanChunks).
//
// If the source directory has multiple source files, these are processed in
// alphabetical order; this must be a topological sort of the definitions or the
// Lean code will be out-of-order. Sorting ensures the results are stable
// and not dependent on map or directory iteration order.
func translatePackage(pkg *packages.Package, config declfilter.FilterConfig, configDir string,
	models *util.Models) (glang.File, error) {
	if len(pkg.Errors) > 0 {
		return glang.File{}, errors.Errorf(
			"could not load package %v:\n%v", pkg.PkgPath,
			pkgErrors(pkg.Errors))
	}
	ctx := NewPkgCtx(pkg, util.ExtendFilter(pkg, config, declfilter.New(config)))
	ctx.configDir = configDir
	f := ctx.initFile(pkg, config)
	if errs := ctx.checkSkipConfig(pkg, config); len(errs) != 0 {
		return f, errors.Wrap(MultipleErrors(errs), "conversion failed")
	}
	preDecls, decls, errs := ctx.files(pkg.Syntax)
	errs = append(errs, ctx.checkModelLayouts(pkg.Syntax, models)...)
	errs = append(errs, ctx.checkModelDecls(pkg.Syntax, models)...)

	f.PreHeaderDecls = preDecls
	f.Decls = decls
	leanChunks(&f)
	if len(errs) != 0 {
		return f, errors.Wrap(MultipleErrors(errs),
			"conversion failed")
	}
	return f, nil
}

// initFile starts the Lean file for a package: its header (after the code
// imports) and footer.
func (ctx *Ctx) initFile(pkg *packages.Package, config declfilter.FilterConfig) (f glang.File) {
	f.PkgPath = pkg.PkgPath
	var h strings.Builder
	if config.Bootstrap.Enabled {
		h.WriteString("public import Perennial.Golang.Defn.Pre\n")
		for _, m := range config.Bootstrap.Prelude {
			h.WriteString("public import " + m + "\n")
		}
	} else {
		h.WriteString("public import Perennial.Golang.Defn\n")
	}
	if ctx.filter.HasTrusted() {
		h.WriteString("public import " + glang.LeanModule(glang.LeanRootPrefix(pkg.PkgPath)+"TrustedCode", pkg.PkgPath) + "\n")
	}
	ns := glang.LeanNamespace(pkg.PkgPath)
	pkgId := fmt.Sprintf("namespace pkg_id\nnoncomputable def %s : GoString := %s\nend pkg_id\n\n",
		ns, glang.LeanStringLit(pkg.PkgPath))
	f.Header = h.String() + leanSectionHeader(ns, pkgId)
	f.Footer = fmt.Sprintf("\nend %s\n\nend\nend Perennial\n", ns)
	return
}

// leanSectionHeader is the part of the header of a module of a package's
// translation after its imports, with pre declared before the package's
// namespace.
func leanSectionHeader(ns string, pre string) string {
	return "\n@[expose] public section\n" +
		"\n" + glang.LeanFileOptions +
		"\nnamespace Perennial\n" +
		"noncomputable section\n\n" +
		pre +
		"namespace " + ns
}

// The translation of a package whose TypeAssumptions classes have more fields
// than this is split into chunks, so that lake can check them in parallel (as
// proofgen splits the generated proofs of a large package).
const chunkThreshold = 1000

// leanChunks splits the translation of a large package over several modules
// (leaving a small package in one). The TypeAssumptions classes are about half
// of the cost of checking a package with many types, and only the package's
// Assumptions class refers to them: chunk0 has every other declaration,
// chunk1..chunkN have the classes (in order, about the same number of fields
// in each) and import chunk0, and the package's module re-exports the chunks
// and declares the Assumptions class.
func leanChunks(f *glang.File) {
	total := 0
	for _, d := range f.Decls {
		if c, ok := d.(typeAssumptionsDecl); ok {
			total += c.fields
		}
	}
	if total <= chunkThreshold {
		return
	}
	target := max(chunkThreshold/2, total/12)

	chunk0 := *f
	chunk0.Decls = nil
	var classes [][]glang.Decl
	var assumptions []glang.Decl
	cost := 0
	for _, d := range f.Decls {
		switch d := d.(type) {
		case typeAssumptionsDecl:
			if len(classes) == 0 || cost >= target {
				classes = append(classes, nil)
				cost = 0
			}
			classes[len(classes)-1] = append(classes[len(classes)-1], d)
			cost += d.fields
		case packageAssumptionsDecl:
			assumptions = append(assumptions, d)
		default:
			chunk0.Decls = append(chunk0.Decls, d)
		}
	}

	module := glang.LeanModule(glang.LeanRootPrefix(f.PkgPath)+"Code", f.PkgPath)
	ns := glang.LeanNamespace(f.PkgPath)
	f.Chunks = map[string]glang.File{"chunk0": chunk0}
	imports := "public import " + module + ".chunk0\n"
	for i, ds := range classes {
		name := fmt.Sprintf("chunk%d", i+1)
		f.Chunks[name] = glang.File{
			PkgPath: f.PkgPath,
			Header:  "public import " + module + ".chunk0\n" + leanSectionHeader(ns, ""),
			Decls:   ds,
			Footer:  f.Footer,
		}
		imports += "public import " + module + "." + name + "\n"
	}
	f.PreHeaderDecls = nil
	f.Header = imports + leanSectionHeader(ns, "")
	f.Decls = assumptions
}

// TranslatePackages loads packages by a list of patterns and translates them
// all, producing one file per matched package.
//
// opts are the build tags and overlay the packages are loaded with (see
// util.NewPackageConfig), and the Go models of the goose configs' [model]
// tables are applied (util.LoadPackages).
//
// The errs list contains errors corresponding to each package (in parallel with
// the files list). patternErr is only non-nil if the patterns themselves have
// a syntax error, or the Go models have a config error.
func TranslatePackages(configDir string, modDir string, opts util.LoadOptions,
	pkgPattern ...string) (files []glang.File, errs []error, patternErr error) {
	pkgs, models, patternErr := util.LoadPackages(modDir, configDir, true, opts, pkgPattern...)

	if patternErr != nil {
		return
	}
	if len(pkgs) == 0 {
		// consider matching nothing to be an error, unlike packages.Load
		return nil, nil,
			errors.New("patterns matched no packages")
	}
	files = make([]glang.File, len(pkgs))
	errs = make([]error, len(pkgs))
	var wg sync.WaitGroup
	wg.Add(len(pkgs))

	// TODO now
	for i, pkg := range pkgs {
		go func() {
			defer wg.Done()
			config, err := util.ReadConfig(configDir, pkg.PkgPath)
			if err != nil {
				errs[i] = err
				return
			}
			files[i], errs[i] = translatePackage(pkg, config, configDir, models)
		}()
	}
	wg.Wait()

	return
}
