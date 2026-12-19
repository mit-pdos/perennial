package goose

import (
	"fmt"
	"go/ast"
	"go/token"
	"sort"
	"strings"
	"sync"
	"unicode"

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

// The translation of a package whose function and method bodies (the .impl
// definitions) take more Lean source than this, in bytes, puts them in chunks
// of about this size (at most maxImplChunks of them). Checking a module costs
// about as much as its size (parsing and elaborating terms, one declaration
// after the other), and a package's bodies are most of it: etcdserverpb's
// 7.9 MB of bodies took 45s in one module, all of it on the critical path of
// any proof importing the package.
const implChunkBytes = 512 * 1024
const maxImplChunks = 16

// funcImplDecl is the definition of a function's or method's body (X.impl).
// Only the TypeAssumptions classes and the package's Assumptions class refer to
// one, so a large package's bodies go in modules of their own (see
// leanChunks).
type funcImplDecl struct {
	glang.FuncDecl
}

// leanChunks splits the translation of a large package over several modules
// (leaving a small package in one), by moving out of the package's module the
// declarations nothing else in it refers to, in modules lake checks in
// parallel. The TypeAssumptions classes are about half of the cost of checking
// a package with many types, and the function bodies most of the cost of one
// with much code; only the classes refer to the bodies, and only the package's
// Assumptions class to the classes. chunk0 has every other declaration, in the
// same order; when the classes are split (more than chunkThreshold fields),
// chunk1..chunkM have them (in order, about the same number of fields in each);
// when the bodies are split (more than implChunkBytes), the next chunks have
// them (in order, about the same size each), and import chunk0. A class chunk
// imports chunk0 and the chunks of the bodies its classes refer to. The
// package's module re-exports the chunks and declares the Assumptions class,
// and the classes when they are not split.
func leanChunks(f *glang.File) {
	fields, implBytes := 0, 0
	for _, d := range f.Decls {
		switch d := d.(type) {
		case typeAssumptionsDecl:
			fields += d.fields
		case funcImplDecl:
			implBytes += len(d.LeanDecl())
		}
	}
	splitClasses := fields > chunkThreshold
	splitImpls := implBytes > implChunkBytes
	if !splitClasses && !splitImpls {
		return
	}
	classTarget := max(chunkThreshold/2, fields/12)
	implTarget := max(implChunkBytes, implBytes/maxImplChunks)

	chunk0 := *f
	chunk0.Decls = nil
	var classes, impls [][]glang.Decl
	var rest []glang.Decl
	classCost, implCost := 0, 0
	for _, d := range f.Decls {
		switch d := d.(type) {
		case typeAssumptionsDecl:
			if !splitClasses {
				rest = append(rest, d)
				continue
			}
			if len(classes) == 0 || classCost >= classTarget {
				classes = append(classes, nil)
				classCost = 0
			}
			classes[len(classes)-1] = append(classes[len(classes)-1], d)
			classCost += d.fields
		case packageAssumptionsDecl:
			rest = append(rest, d)
		case funcImplDecl:
			if !splitImpls {
				chunk0.Decls = append(chunk0.Decls, d)
				continue
			}
			if len(impls) == 0 || implCost >= implTarget {
				impls = append(impls, nil)
				implCost = 0
			}
			impls[len(impls)-1] = append(impls[len(impls)-1], d)
			implCost += len(d.LeanDecl())
		default:
			chunk0.Decls = append(chunk0.Decls, d)
		}
	}

	module := glang.LeanModule(glang.LeanRootPrefix(f.PkgPath)+"Code", f.PkgPath)
	ns := glang.LeanNamespace(f.PkgPath)
	chunkName := func(i int) string { return fmt.Sprintf("chunk%d", i) }
	f.Chunks = map[string]glang.File{"chunk0": chunk0}
	imports := "public import " + module + ".chunk0\n"
	// the chunk of each body, by its Lean name
	implChunk := make(map[string]int)
	for i, ds := range impls {
		n := 1 + len(classes) + i
		for _, d := range ds {
			implChunk[glang.LeanIdent(d.(funcImplDecl).Name)] = n
		}
	}
	for i, ds := range classes {
		n := 1 + i
		header := "public import " + module + ".chunk0\n"
		for _, c := range implChunksReferenced(ds, implChunk) {
			header += "public import " + module + "." + chunkName(c) + "\n"
		}
		f.Chunks[chunkName(n)] = glang.File{
			PkgPath: f.PkgPath,
			Header:  header + leanSectionHeader(ns, ""),
			Decls:   ds,
			Footer:  f.Footer,
		}
		imports += "public import " + module + "." + chunkName(n) + "\n"
	}
	for i, ds := range impls {
		n := 1 + len(classes) + i
		f.Chunks[chunkName(n)] = glang.File{
			PkgPath: f.PkgPath,
			Header:  "public import " + module + ".chunk0\n" + leanSectionHeader(ns, ""),
			Decls:   ds,
			Footer:  f.Footer,
		}
		imports += "public import " + module + "." + chunkName(n) + "\n"
	}
	f.PreHeaderDecls = nil
	f.Header = imports + leanSectionHeader(ns, "")
	f.Decls = rest
}

// implChunksReferenced is the sorted list of the chunks of the bodies that the
// declarations ds refer to (a body's name is one of their space- or
// parenthesis-separated words).
func implChunksReferenced(ds []glang.Decl, implChunk map[string]int) []int {
	seen := make(map[int]bool)
	for _, d := range ds {
		words := strings.FieldsFunc(d.LeanDecl(), func(r rune) bool {
			return unicode.IsSpace(r) || strings.ContainsRune("()[],", r)
		})
		for _, w := range words {
			if c, ok := implChunk[w]; ok {
				seen[c] = true
			}
		}
	}
	var cs []int
	for c := range seen {
		cs = append(cs, c)
	}
	sort.Ints(cs)
	return cs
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
