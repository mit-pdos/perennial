// Package goose implements conversion from Go source to Perennial definitions.
//
// The exposed interface allows converting individual files as well as whole
// packages to a single Lean file with all the converted definitions, which
// include user-defined structs in Go as Lean structures and a GooseLang
// function for each Go function.
//
// See goose/README.md for a high-level overview.
package goose

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"go/version"
	"iter"
	"log"
	"maps"
	"math"
	"math/big"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"github.com/mit-pdos/perennial/goose/declfilter"
	"github.com/mit-pdos/perennial/goose/glang"
	"github.com/mit-pdos/perennial/goose/modelcheck"
	"github.com/mit-pdos/perennial/goose/util"
	"github.com/mit-pdos/perennial/goose/util/toposort"
	"golang.org/x/tools/go/packages"
)

type outputDecls struct {
	importDecls    []glang.Decl
	typeNamedDecls []glang.Decl
	typeAliasDecls []glang.Decl
	// the field lists and go.GoTypes of the unnamed struct types
	anonStructDecls []glang.Decl
	constDecls      []glang.Decl
	varDecls        []glang.Decl
	funcDecls       []glang.Decl
	funcImplDecls   []glang.Decl
	finalDecls      []glang.Decl
}

func (o *outputDecls) decls() []glang.Decl {
	return slices.Concat(
		o.typeNamedDecls,
		o.anonStructDecls,
		o.typeAliasDecls,
		o.constDecls,
		o.varDecls,
		o.funcDecls,
		o.funcImplDecls,
		o.finalDecls,
	)
}

func (o *outputDecls) preHeaderDecls() []glang.Decl {
	return o.importDecls
}

// Ctx is a context for resolving Go code's types and source code
type Ctx struct {
	info    *types.Info
	locals  *modelcheck.Locals
	pkgPath string

	// The name of the GoString holding the package's full path (see
	// glang.LeanPkgId).
	pkgIdent string
	errorReporter

	// XXX: this is so we can determine the expected return type when handling a
	// `returnStmt` so the appropriate conversion is inserted
	curFuncType *types.Signature

	// Should be set to true when encountering a defer statement in the body of
	// a function to communicate to its top-level funcDecl that it should
	// include a defer prelude+prologue.
	usesDefer bool

	// Set when the function's own body defers a function literal that calls
	// recover(), or a function or method in `recovering`: the function is
	// wrapped with `with_defer_recover:`, which binds the `$panic` cell that
	// recover() reads and clears.
	usesRecover bool
	// The cell that recover() reads and clears: `$panic` directly in a function
	// literal that is the operand of a `defer` statement, `$recover` directly in
	// the body of a `'deferred` declaration (see funcDecl), and "" (recover() is
	// unsupported) elsewhere.
	recoverCell string
	// The translated functions and methods of the package whose own body calls
	// recover() (see recoveringFuncs).
	recovering map[*types.Func]bool
	// the next function literal translated is the operand of a `defer`
	nextFuncLitDeferred bool

	globalVars []*ast.Ident
	// trusted variables with no initializer (`var X T`): their X'init, defined
	// in TrustedCode, is their whole initialization (in place of an allocation)
	trustedNoInitVars []*ast.Ident
	functions         []*ast.FuncDecl
	namedTypeSpecs    []*ast.TypeSpec
	localTypes        map[string]bool // names of the types declared in functions
	// the unnamed struct types (with fields) the translation mentions, by
	// name, in the order they were met (a struct after those its fields
	// mention; see anonStructOf)
	anonStructs     map[string]*anonStruct
	anonStructOrder []*anonStruct
	// glangType is translating a type declared before the package's aliases
	// may be (the field types of an unnamed struct type, an alias's target),
	// and writes the package's aliases as the types they denote
	beforeAliases bool

	importNames map[string]*types.PkgName
	// spellOut: glangType writes the types this translation cannot name
	// (typeNameable) as what they denote (nameableSignature)
	spellOut           bool
	importNamesOrdered []*types.PkgName
	// Full Go import path -> Assumptions class field name. For colliding
	// package names, imports ending in "a/v1" and "b/v1" become
	// "import_a_v1_Assumption" and "import_b_v1_Assumption" rather than both
	// using package name "v1".
	importAssumptions map[string]string
	// the packages the translation refers to (pkgRef) that it does not import
	// (importNames): their modules are imported and their Assumptions classes
	// join this package's Assumptions, while initialization and pkgImportedPkgs
	// keep following the Go imports (importNamesOrdered)
	referencedPkgs map[string]*types.Package

	// the package's init functions, in initialization order
	inits []*ast.FuncDecl

	filter declfilter.DeclFilter
	out    outputDecls

	// The goose config directory, to read the skip entries of the packages
	// this one imports (see skip.go).
	configDir string
	// imported package path -> its skipped variables -> reason
	depSkips map[string]map[string]string
	// the package's skipped variables, in source order
	skipped []skippedVar
	// whether the package skips blank variables (then it skips all of them)
	skipsBlank bool
	// the translated declaration being translated, for error messages
	curDecl string
	// the files whose Go language version (go.mod's go line, or a //go:build
	// line) is before go1.22, where a loop's iterations share its variables,
	// with that version
	sharedLoopVars map[*token.File]string
}

// NewPkgCtx initializes a context based on a properly loaded package
func NewPkgCtx(pkg *packages.Package, filter declfilter.DeclFilter) Ctx {
	return Ctx{
		info:              pkg.TypesInfo,
		locals:            modelcheck.NewLocals(pkg.TypesInfo, pkg.Syntax),
		pkgPath:           pkg.PkgPath,
		pkgIdent:          glang.LeanPkgId(pkg.PkgPath),
		errorReporter:     newErrorReporter(pkg.Fset),
		importNames:       make(map[string]*types.PkgName),
		importAssumptions: make(map[string]string),
		referencedPkgs:    make(map[string]*types.Package),
		filter:            filter,
		localTypes:        make(map[string]bool),
		anonStructs:       make(map[string]*anonStruct),
		inits:             initFuncs(pkg.Syntax),
		recovering:        recoveringFuncs(pkg, filter),
		sharedLoopVars:    sharedLoopVarFiles(pkg),
	}
}

// sharedLoopVarFiles returns the files of pkg whose language version is before
// go1.22, with that version: Go gives each loop iteration its own variables
// only from go1.22 on, and picks the semantics by each file's version. A file
// without a version (a package in no module, such as the standard library's)
// has the toolchain's.
func sharedLoopVarFiles(pkg *packages.Package) map[*token.File]string {
	files := make(map[*token.File]string)
	for _, f := range pkg.Syntax {
		v := pkg.TypesInfo.FileVersions[f]
		if v != "" && version.Compare(version.Lang(v), "go1.22") < 0 {
			files[pkg.Fset.File(f.Pos())] = v
		}
	}
	return files
}

// perIterationLoopVar refuses a loop variable x that loopVarEscapes in a file
// where Go shares it among the iterations: goose translates one per iteration.
func (ctx *Ctx) perIterationLoopVar(x *ast.Ident) {
	if v, ok := ctx.sharedLoopVars[ctx.fset.File(x.Pos())]; ok {
		ctx.unsupported(x, "loop variable %s is captured or its address taken, and "+
			"this file's language version %s (before go1.22) shares it among the iterations", x.Name, v)
	}
}

// recoveringFuncs returns the translated functions and methods of pkg whose own
// body calls recover(). Each such F is translated only as `F'deferred`, which
// takes the cell recover() reads as an extra parameter `$recover` and is what
// `defer F(...)` calls. The ordinary F keeps its name (its `GoString`, and its
// entry in the method sets) but has no declaration and no `FuncUnfold` or
// `MethodUnfold`: Go's recover() stops a panic only when called directly by a
// deferred function, and goose knows which function that is only for
// `defer F(...)`.
func recoveringFuncs(pkg *packages.Package, filter declfilter.DeclFilter) map[*types.Func]bool {
	recovering := make(map[*types.Func]bool)
	for _, f := range pkg.Syntax {
		for _, d := range f.Decls {
			d, ok := d.(*ast.FuncDecl)
			if !ok || d.Body == nil || (d.Recv == nil && d.Name.Name == "init") {
				continue
			}
			fn, ok := pkg.TypesInfo.Defs[d.Name].(*types.Func)
			if ok && fn.Name() != "_" && filter.GetAction(funcName(fn)) == declfilter.Translate &&
				callsRecoverDirectly(pkg.TypesInfo, d.Body) {
				recovering[fn] = true
			}
		}
	}
	return recovering
}

func initFuncs(fs []*ast.File) []*ast.FuncDecl {
	var inits []*ast.FuncDecl
	for _, f := range fs {
		for _, d := range f.Decls {
			if d, ok := d.(*ast.FuncDecl); ok && d.Recv == nil && d.Name.Name == "init" {
				inits = append(inits, d)
			}
		}
	}
	return inits
}

func (ctx *Ctx) paramList(fs *ast.FieldList) (names []glang.Binder, types []glang.Expr) {
	for _, f := range fs.List {
		for _, name := range f.Names {
			names = append(names, glang.Binder{
				Name: name.Name,
			})
			types = append(types, ctx.glangType(f, ctx.typeOf(f.Type)))
		}
		if len(f.Names) == 0 { // Unnamed parameter
			names = append(names, glang.Binder{
				Name: "_",
			})
			types = append(types, ctx.glangType(f, ctx.typeOf(f.Type)))
		}
	}
	return names, types
}

func (ctx *Ctx) termIdent(x string) glang.Expr {
	return glang.TermIdent(x)
}

// typeParamName is the name of a type parameter in the translation
// (glang.TypeParamName).
func typeParamName(tp *types.TypeParam) string {
	return glang.TypeParamName(tp.Obj().Name(), tp.Index())
}

// typeParamNames are the names of a type parameter list in the translation.
func typeParamNames(tps *types.TypeParamList) []string {
	var names []string
	for i := range tps.Len() {
		names = append(names, typeParamName(tps.At(i)))
	}
	return names
}

func (ctx *Ctx) typeParamList(fs *ast.FieldList) []string {
	var typeParams []string
	if fs == nil {
		return nil
	}
	for _, f := range fs.List {
		for _, name := range f.Names {
			typeParams = append(typeParams, glang.TypeParamName(name.Name, len(typeParams)))
		}

		if len(f.Names) == 0 { // Unnamed parameter
			ctx.unsupported(fs, "unnamed type parameters")
		}
	}
	return typeParams
}

func addSourceDoc(doc *ast.CommentGroup, comment *string) {
	if doc == nil {
		return
	}
	if *comment != "" {
		*comment += "\n\n"
	}
	*comment += strings.TrimSuffix(doc.Text(), "\n")
}

func (ctx *Ctx) addSourceFile(d *ast.FuncDecl, comment *string) {
	if *comment != "" {
		*comment += "\n\n"
	}
	f := ctx.fset.Position(d.Name.Pos())
	f.Filename = filepath.Base(f.Filename)
	*comment += "go: " + f.String()
}

// TODO: make this the input to handleImplicitConversion?
type exprWithInfo struct {
	e glang.Expr
	t types.Type // for conversions
	n ast.Node   // for printing a location in error messages
}

func (ctx *Ctx) sliceLiteralAux(es []exprWithInfo, expectedType types.Type) glang.Expr {
	var expr glang.Expr = glang.VerbatimExpr("#slice.nil")

	if len(es) > 0 {
		var sliceLitArgs []glang.Expr
		for i := 0; i < len(es); i++ {
			sliceLitArgs = append(sliceLitArgs,
				glang.NewCallExpr(
					glang.VerbatimExpr("KeyedElement"),
					glang.VerbatimExpr("None"),
					glang.NewCallExpr(
						glang.VerbatimExpr("ElementExpression"),
						ctx.glangType(es[i].n, expectedType),
						glang.IdentExpr(fmt.Sprintf("$sl%d", i))),
				),
			)
		}
		expr = glang.NewCallExpr(glang.VerbatimExpr("CompositeLiteral"),
			ctx.glangType(es[0].n, types.NewSlice(expectedType)),
			glang.NewCallExpr(glang.VerbatimExpr("LiteralValue"), glang.ListExpr(sliceLitArgs)),
		)

		for i := len(es); i > 0; i-- {
			expr = glang.LetExpr{
				Names:   []string{fmt.Sprintf("$sl%d", i-1)},
				ValExpr: ctx.handleImplicitConversion(es[i-1].n, es[i-1].t, expectedType, es[i-1].e),
				Cont:    expr,
			}
		}
		expr = glang.ParenExpr{Inner: expr}
	}
	return expr
}

// Deals with the arguments, but does not actually invoke the function. That
// should be done in the continuation. The continuation can assume the arguments
// are bound to "$a0", "$a1", ....
func (ctx *Ctx) callExprPrelude(call *ast.CallExpr, cont glang.Expr) (expr glang.Expr) {
	funcSig, ok := ctx.typeOf(call.Fun).Underlying().(*types.Signature)
	if !ok {
		ctx.nope(call.Fun, "function should have signature type, got %T", types.Unalias(ctx.typeOf(call.Fun)))
	}

	expr = cont

	var intermediates []exprWithInfo
	intermediatesDone := false
	// look for special case of multi-return pass through
	if len(call.Args) == 1 {
		if tupleType, ok := ctx.typeOf(call.Args[0]).(*types.Tuple); ok {
			intermediatesDone = true
			for i := range tupleType.Len() {
				intermediates = append(intermediates,
					exprWithInfo{
						e: glang.IdentExpr(fmt.Sprintf("$ret%d", i)),
						t: tupleType.At(i).Type(),
						n: call.Args[0],
					})
			}
			// destructure the inner call at the end
			defer func() {
				var names []string
				for i := range tupleType.Len() {
					names = append(names, fmt.Sprintf("$ret%d", i))
				}
				expr = glang.LetExpr{
					Names:   names,
					ValExpr: glang.ParenExpr{Inner: ctx.expr(call.Args[0])},
					Cont:    expr,
				}
			}()
		}
	}
	if !intermediatesDone {
		for i := range len(call.Args) {
			intermediates = append(intermediates,
				exprWithInfo{
					e: ctx.expr(call.Args[i]),
					t: ctx.typeOf(call.Args[i]),
					n: call.Args[i],
				})
		}
	}

	var i int = funcSig.Params().Len()
	if funcSig.Variadic() && call.Ellipsis == token.NoPos {
		// construct a slice literal for all the arguments including and after
		// the last one listed in funcSig.
		expr = glang.LetExpr{
			Names: []string{fmt.Sprintf("$a%d", i-1)},
			ValExpr: ctx.sliceLiteralAux(intermediates[i-1:],
				funcSig.Params().At(i-1).Type().(*types.Slice).Elem()),
			Cont: expr,
		}
		i--
	}
	for ; i > 0; i-- {
		paramTy := funcSig.Params().At(i - 1).Type()
		// handle `append` special case for strings
		if ctx.appendWithEllipsis(call) {
			paramTy = funcSig.Params().At(0).Type()
		}
		// handle `copy` special case for strings
		if ctx.isCopy(call) {
			paramTy = funcSig.Params().At(0).Type()
		}
		expr = glang.LetExpr{
			Names: []string{fmt.Sprintf("$a%d", i-1)},
			ValExpr: ctx.handleImplicitConversion(intermediates[i-1].n,
				intermediates[i-1].t, paramTy, intermediates[i-1].e),
			Cont: expr,
		}
	}
	return
}

// The names callExprPrelude binds the arguments to, one per parameter.
func (ctx *Ctx) callArgs(call *ast.CallExpr) []glang.Expr {
	funcSig, ok := ctx.typeOf(call.Fun).Underlying().(*types.Signature)
	if !ok {
		ctx.nope(call.Fun, "function should have signature type, got %T", types.Unalias(ctx.typeOf(call.Fun)))
	}
	var args []glang.Expr
	for i := range funcSig.Params().Len() {
		args = append(args, glang.IdentExpr(fmt.Sprintf("$a%d", i)))
	}
	return args
}

func (ctx *Ctx) appendWithEllipsis(call *ast.CallExpr) bool {
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	return ok && ctx.info.Types[call.Fun].IsBuiltin() && id.Name == "append" &&
		call.Ellipsis != token.NoPos
}

func (ctx *Ctx) isCopy(call *ast.CallExpr) bool {
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	return ok && ctx.info.Types[call.Fun].IsBuiltin() && id.Name == "copy"
}

func (ctx *Ctx) conversionExpr(s *ast.CallExpr) glang.Expr {
	if len(s.Args) != 1 {
		ctx.nope(s, "expect exactly one argument in a conversion")
	}
	toType := ctx.info.TypeOf(s.Fun)
	fromType := ctx.info.TypeOf(s.Args[0])
	if _, ok := toType.(*types.TypeParam); ok {
		// T(c) of a float constant c is c's exact value represented at the type
		// argument, not c at its default type float64 (as go/types records it)
		if val := ctx.info.Types[s.Args[0]].Value; val != nil && val.Kind() == constant.Float {
			if k, lit := untypedLiteral(val, true); lit != nil {
				return ctx.handleImplicitConversion(s, types.Typ[k], toType, lit)
			}
		}
	}
	return ctx.handleImplicitConversion(s, fromType, toType, ctx.expr(s.Args[0]))
}

// This handles:
// - make() and new() because they uniquely take a type as a normal parameter.
func (ctx *Ctx) maybeHandleSpecialBuiltin(s *ast.CallExpr) (glang.Expr, bool) {
	if !ctx.info.Types[s.Fun].IsBuiltin() {
		return nil, false
	}

	// unsafe.{Add,Slice,SliceData,String}: a call of «unsafe».<Name> at the types of its
	// operands; the semantics decides the rest (Perennial/Golang/Defn/Unsafe.lean).
	// unsafe.StringData is refused: the model keeps a string as a value, not as bytes in
	// memory, so it has no pointer to give.
	if sel, ok := s.Fun.(*ast.SelectorExpr); ok {
		b, ok := ctx.info.Uses[sel.Sel].(*types.Builtin)
		if ok {
			var tys glang.ListExpr
			switch b.Name() {
			case "Add", "String":
				sig := ctx.typeOf(s.Fun).(*types.Signature)
				tys = append(tys, ctx.glangType(s.Fun, sig.Params().At(1).Type()))
			case "Slice":
				sig := ctx.typeOf(s.Fun).(*types.Signature)
				tys = append(tys, ctx.glangType(s.Fun, sig.Params().At(0).Type().(*types.Pointer).Elem()))
				tys = append(tys, ctx.glangType(s.Fun, sig.Params().At(1).Type()))
			case "SliceData":
				sig := ctx.typeOf(s.Fun).(*types.Signature)
				tys = append(tys, ctx.glangType(s.Fun, sig.Params().At(0).Type().(*types.Slice).Elem()))
			case "StringData":
				ctx.unsupported(s.Fun, "unsafe.StringData")
			default:
				ctx.unsupported(s.Fun, "builtin that isn't an ident")
			}
			fn := glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
				glang.VerbatimExpr("«unsafe»."+b.Name()), tys, glang.Tt)
			return ctx.callExprPrelude(s, glang.NewCallExpr(fn, ctx.callArgs(s)...)), true
		}
	}

	f, ok := s.Fun.(*ast.Ident)
	if !ok {
		ctx.unsupported(s.Fun, "builtin that isn't an ident")
	}

	switch f.Name {
	case "make":
		sig := ctx.typeOf(s.Fun).(*types.Signature)
		ty := ctx.glangType(s.Fun, sig.Params().At(0).Type())
		switch sig.Params().Len() {
		case 1:
			return glang.NewCallExpr(
				glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
					glang.VerbatimExpr("go.make1"), glang.ListExpr{ty}, glang.Tt),
				glang.Tt), true
		case 2:
			return glang.NewCallExpr(
				glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
					glang.VerbatimExpr("go.make2"), glang.ListExpr{ty}, glang.Tt),
				ctx.exprIntoType(s.Args[1], types.Typ[types.Int])), true
		case 3:
			return glang.NewCallExpr(
				glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
					glang.VerbatimExpr("go.make3"), glang.ListExpr{ty}, glang.Tt),
				ctx.exprIntoType(s.Args[1], types.Typ[types.Int]),
				ctx.exprIntoType(s.Args[2], types.Typ[types.Int])), true
		default:
			ctx.nope(s, "Too many or too few arguments to make")
			return glang.CallExpr{}, true
		}
	case "new":
		tv := ctx.info.Types[s.Args[0]]
		var ty glang.Expr
		var e glang.Expr
		if tv.IsType() {
			ty = ctx.glangType(s.Args[0], tv.Type)
			e = glang.NewCallExpr(glang.VerbatimExpr("GoZeroVal"), ty, glang.Tt)
		} else {
			ty = ctx.glangType(s.Args[0], ctx.typeOf(s.Args[0]))
			e = ctx.expr(s.Args[0])
		}
		return glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"), ty, e), true
	case "recover":
		if ctx.recoverCell == "" {
			ctx.unsupported(s, "recover() is supported only directly in a function or method "+
				"declaration or in a function literal deferred by a defer statement")
		}
		return glang.NewCallExpr(glang.VerbatimExpr("recoverPanic"), glang.IdentExpr(ctx.recoverCell)), true
	}

	return nil, false
}

func (ctx *Ctx) callExpr(s *ast.CallExpr) glang.Expr {
	if ctx.info.Types[s.Fun].IsType() {
		return ctx.conversionExpr(s)
	} else if ctx.info.Types[s].Value != nil {
		// constant call, e.g. unsafe.Sizeof(x) or len of an array
		return ctx.constantLiteral(s)
	} else if e, ok := ctx.maybeHandleSpecialBuiltin(s); ok {
		return e
	} else {
		return ctx.callExprPrelude(s, glang.NewCallExpr(ctx.expr(s.Fun), ctx.callArgs(s)...))
	}
}

func (ctx *Ctx) qualifiedName(obj types.Object) string {
	name := obj.Name()
	if obj.Pkg() == nil {
		return name
	} else if ctx.pkgPath == obj.Pkg().Path() {
		// no module name needed
		return name
	}
	return fmt.Sprintf("%s.%s", ctx.pkgRef(obj.Pkg()), name)
}

func (ctx *Ctx) selectorExprAddr(e *ast.SelectorExpr) glang.Expr {
	selection := ctx.info.Selections[e]
	if selection == nil {
		if v, ok := ctx.info.ObjectOf(e.Sel).(*types.Var); ok {
			ctx.checkNotSkipped(e, v)
			return glang.NewCallExpr(glang.VerbatimExpr("GlobalVarAddr"),
				ctx.termIdent(ctx.pkgRef(v.Pkg())+"."+v.Name()),
				glang.Tt,
			)
		} else {
			ctx.unsupported(e, "address of external package selection that is not a variable")
		}
	}

	switch selection.Kind() {
	case types.FieldVal:
		if ctx.info.Types[e.X].Addressable() {
			expr, curType, index := ctx.exprAddr(e.X), selection.Recv(), selection.Index()
			ctx.fieldAddrSelection(e, index, &curType, &expr)
			return expr
		} else {
			expr, curType, index := ctx.expr(e.X), selection.Recv(), selection.Index()
			ctx.fieldSelection(e.X, &index, &curType, &expr)
			if len(index) == 0 {
				ctx.nope(e, "expected addressable expression")
			}
			ctx.fieldAddrSelection(e.X, index, &curType, &expr)
			return expr
		}
	case types.MethodVal:
		ctx.nope(e, "method val is not addressable")
	case types.MethodExpr:
		ctx.nope(e, "method expr is not addressable")
	}
	ctx.nope(e, "unexpected kind of selection")
	panic("unreachable")
}

// Requires that `old(expr) : old(curType)` and that `old(curType)` be a struct
// type. This walks down the selection specified by `index` up until it sees a
// pointer field, then returns. Its intent is to be combined with
// fieldAddrSelection to go the rest of the way.
//
// If len(index) > 0, then `expr : ptr<curType>`.
// If len(index) == 0, then `expr : curType`.
func (ctx *Ctx) fieldSelection(n locatable, index *[]int, curType *types.Type, expr *glang.Expr) {
	for ; len(*index) > 0; *index = (*index)[1:] {
		i := (*index)[0]
		info, ok := ctx.getStructInfo(*curType)
		if !ok {
			ctx.nope(n, "expected (pointer to) struct type for base of selector, got %s", *curType)
		}

		if info.throughPointer {
			// XXX: this is to feed into fieldAddrSelection (see comment above this func).
			*curType = (*curType).Underlying().(*types.Pointer).Elem()
			return
		}
		v := info.structType.Field(i)
		*expr = glang.NewCallExpr(glang.VerbatimExpr("StructFieldGet"),
			ctx.structInfoToGlangType(n, info), glang.TermString(v.Name()), *expr)
		*curType = v.Type()
	}
}

// Requires `old(expr) : ptr<old(curType)>`.
// This walks down the selection specified by `index` all the way to the end,
// returning an expression representing the address of that selected field.
func (ctx *Ctx) fieldAddrSelection(n locatable, index []int, curType *types.Type, expr *glang.Expr) {
	for _, i := range index {
		info, ok := ctx.getStructInfo(*curType)
		if !ok {
			ctx.nope(n, "expected (pointer to) struct type for base of selector, got %s", *curType)
		}
		if info.throughPointer {
			*expr = glang.DerefExpr{X: *expr, Ty: ctx.glangType(n, *curType)}
		}
		v := info.structType.Field(i)

		*expr = glang.NewCallExpr(glang.VerbatimExpr("StructFieldRef"),
			ctx.glangType(n, info.goType()), glang.StringLiteral{Value: v.Name()}, *expr)
		*curType = v.Type()
	}
}

func (ctx *Ctx) selectorExpr(e *ast.SelectorExpr) glang.Expr {
	selection := ctx.info.Selections[e]
	if selection == nil {
		if _, ok := ctx.info.ObjectOf(e.Sel).(*types.Var); ok {
			ctx.nope(e, "global variable from external package should be handled by exprAddr")
		} else if f, ok := ctx.info.ObjectOf(e.Sel).(*types.Func); ok {
			// package-qualified function
			typeArgs := ctx.info.Instances[e.Sel].TypeArgs
			args := glang.ListExpr(ctx.convertTypeArgsToGlang(nil, typeArgs))
			return glang.NewCallExpr(
				glang.VerbatimExpr("FuncResolve"),
				ctx.termIdent(ctx.pkgRef(f.Pkg())+"."+f.Name()),
				args,
				glang.Tt,
			)
		} else if _, ok := ctx.info.ObjectOf(e.Sel).(*types.Const); ok && ctx.info.Types[e].Value != nil {
			// A constant of an imported package is a constant expression: it is
			// emitted as its value (at the expression's type, as go/types records
			// it), not as a reference to the other package's declaration, so a
			// translation does not need the other package (`runtime.GOOS`).
			return ctx.constantLiteral(e)
		} else {
			obj := ctx.info.ObjectOf(e.Sel)
			return ctx.handleImplicitConversion(e,
				ctx.info.TypeOf(e.Sel),
				ctx.info.TypeOf(e),
				ctx.termIdent(ctx.pkgRef(obj.Pkg())+"."+e.Sel.Name),
			)
		}
	}

	switch selection.Kind() {
	case types.MethodExpr:
		ctx.unsupported(e, "method expr")
	case types.FieldVal:
		var expr glang.Expr
		index, curType := selection.Index(), selection.Recv()

		if ctx.info.Types[e.X].Addressable() {
			expr = ctx.exprAddr(e.X)
		} else {
			expr = ctx.expr(e.X)
			ctx.fieldSelection(e.X, &index, &curType, &expr)
		}
		if len(index) > 0 {
			ctx.fieldAddrSelection(e.X, index, &curType, &expr)
			expr = glang.DerefExpr{X: expr, Ty: ctx.glangType(e.Sel, curType)}
		}
		return expr

	case types.MethodVal:
		return ctx.methodVal(e, selection, e.Sel.Name)
	}
	panic("unreachable")
}

// methodVal translates the method value e (of the selection selection) as the
// method named name of its receiver: e.X after the implicit selections of
// embedded fields, or its address if the method has a pointer receiver, or what
// it points to if it is a pointer and the method has a value receiver.
func (ctx *Ctx) methodVal(e *ast.SelectorExpr, selection *types.Selection, name string) glang.Expr {
	index, curType := selection.Index(), selection.Recv()
	index = index[:len(index)-1]

	var receiver glang.Expr
	isAddr := ctx.info.Types[e.X].Addressable()
	if isAddr {
		receiver = ctx.exprAddr(e.X)
	} else {
		receiver = ctx.expr(e.X)
		ctx.fieldSelection(e.X, &index, &curType, &receiver)
		isAddr = len(index) > 0
	}
	ctx.fieldAddrSelection(e.X, index, &curType, &receiver)

	ptrType, isPtr := types.Unalias(curType).(*types.Pointer)
	_, ptrMethod := types.Unalias(selection.Obj().(*types.Func).Signature().Recv().Type()).(*types.Pointer)
	if isAddr {
		if ptrMethod && !isPtr {
			curType = types.NewPointer(curType)
		} else {
			receiver = glang.DerefExpr{X: receiver, Ty: ctx.glangType(e.X, curType)}
		}
	}
	if isPtr && !ptrMethod {
		curType = ptrType.Elem()
		receiver = glang.DerefExpr{X: receiver, Ty: ctx.glangType(e.X, curType)}
	}

	return glang.NewCallExpr(glang.VerbatimExpr("MethodResolve"), ctx.glangType(e.X, curType),
		glang.StringLiteral{Value: name}, receiver)
}

type compositeBinding struct {
	name string
	val  glang.Expr
}

func (ctx *Ctx) compositeLiteral(e *ast.CompositeLit) glang.Expr {
	var bindings []compositeBinding
	res := ctx.compositeLiteralWithBindings(e, &bindings, false)

	for i := len(bindings) - 1; i >= 0; i-- {
		res = glang.LetExpr{
			Names:   []string{bindings[i].name},
			ValExpr: bindings[i].val,
			Cont:    res,
		}
	}
	return res
}

func (ctx *Ctx) compositeLiteralWithBindings(e *ast.CompositeLit, bindings *[]compositeBinding, isKey bool) glang.Expr {
	var elements glang.ListExpr

	handleValue := func(ev ast.Expr) glang.Expr {
		switch ev := ev.(type) {
		case *ast.CompositeLit:
			if ev.Type == nil {
				return ctx.compositeLiteralWithBindings(ev, bindings, false)
			}
		}

		name := fmt.Sprintf("$v%d", len(*bindings))
		*bindings = append(*bindings, compositeBinding{name: name, val: ctx.expr(ev)})
		return glang.NewCallExpr(glang.VerbatimExpr("ElementExpression"),
			ctx.glangType(ev, ctx.typeOf(ev)), glang.IdentExpr(name))
	}

	for _, el := range e.Elts {
		var k glang.Expr = glang.VerbatimExpr("None")
		var v glang.Expr

		switch el := el.(type) {
		case *ast.KeyValueExpr:
			done := false
			if elKey, ok := el.Key.(*ast.Ident); ok {
				if vr, ok := ctx.info.Uses[elKey].(*types.Var); ok && vr.Kind() == types.FieldVar {
					k = glang.NewCallExpr(glang.VerbatimExpr("KeyField"),
						glang.StringLiteral{Value: elKey.Name})
					done = true
				}
			}
			if !done {
				// array and slice literal keys are constant indices, which the
				// semantics expects as KeyInteger
				switch underlyingType(ctx.typeOf(e)).(type) {
				case *types.Array, *types.Slice:
					if tv, ok := ctx.info.Types[el.Key]; ok && tv.Value != nil {
						if idx, exact := constant.Int64Val(constant.ToInt(tv.Value)); exact {
							k = glang.NewCallExpr(glang.VerbatimExpr("KeyInteger"), glang.IntToZ(idx))
							done = true
						}
					}
				}
			}
			if !done {
				if elKey, ok := el.Key.(*ast.CompositeLit); ok && elKey.Type == nil {
					k = ctx.compositeLiteralWithBindings(elKey, bindings, true)
					done = true
				}
			}
			if !done {
				name := fmt.Sprintf("$k%d", len(*bindings))
				*bindings = append(*bindings, compositeBinding{name: name, val: ctx.expr(el.Key)})
				k = glang.NewCallExpr(glang.VerbatimExpr("KeyExpression"),
					ctx.glangType(el.Key, ctx.typeOf(el.Key)), glang.IdentExpr(name))
			}
			k = glang.NewCallExpr(glang.VerbatimExpr("Some"), k)
			v = handleValue(el.Value)
		default:
			v = handleValue(el)
		}

		elements = append(elements, glang.NewCallExpr(glang.VerbatimExpr("KeyedElement"), k, v))
	}

	if e.Type != nil {
		return glang.NewCallExpr(glang.VerbatimExpr("CompositeLiteral"),
			ctx.glangType(e.Type, ctx.typeOf(e.Type)),
			glang.NewCallExpr(glang.VerbatimExpr("LiteralValue"), elements))
	} else if isKey {
		return glang.NewCallExpr(glang.VerbatimExpr("KeyLiteralValue"), elements)
	} else {
		return glang.NewCallExpr(glang.VerbatimExpr("ElementLiteralValue"), elements)
	}
}

func (ctx *Ctx) basicLiteral(e *ast.BasicLit) glang.Expr {
	return ctx.constantLiteral(e)
}

func (ctx *Ctx) typeJoin(n ast.Node, t1, t2 types.Type) types.Type {
	if types.AssignableTo(t1, t2) {
		return t2
	} else if types.AssignableTo(t2, t1) {
		return t1
	} else {
		ctx.unsupported(n, "comparison between non-assignable types")
		return nil
	}
}

var shiftOps = map[token.Token]struct{}{
	token.SHL: {},
	token.SHR: {},
}

func (ctx *Ctx) binExpr(e *ast.BinaryExpr) glang.Expr {
	return ctx.binExprWith(e, func() glang.Expr { return ctx.expr(e.X) })
}

// binExprWith is binExpr with x the translation of e.X.
func (ctx *Ctx) binExprWith(e *ast.BinaryExpr, x func() glang.Expr) (expr glang.Expr) {
	// XXX: according to the Go spec, comparisons can occur between types that
	// are "assignable" to one another. This may require a conversion, so we
	// here convert to the appropriate type here.
	//
	// This also handles converting untyped constants to a typed constant.
	xT, yT := ctx.typeOf(e.X), ctx.typeOf(e.Y)
	var compType types.Type
	if _, ok := shiftOps[e.Op]; ok {
		// Shifts should be converted to the type of the base; the shift amount and
		// the base do not need to have a type join (e.g., x << y where x is a uint8
		// and y is a uint32)
		compType = xT
	} else {
		compType = ctx.typeJoin(e, xT, yT)
	}

	op := gooseLangOps[e.Op]

	if t, ok := compType.(*types.Basic); ok {
		switch t.Kind() {
		case types.UntypedInt, types.UntypedRune, types.UntypedString:
			return ctx.constantLiteral(e)
		}
	}
	var y glang.Expr
	if _, ok := shiftOps[e.Op]; ok {
		y = ctx.shiftCount(e.Y, yT)
	} else {
		y = ctx.handleImplicitConversion(e.Y, yT, compType, ctx.expr(e.Y))
	}
	expr = glang.BinaryExpr{
		X: ctx.handleImplicitConversion(e.X, xT, compType, x()),
		Op: glang.BinOp{
			OpId: op,
			Type: ctx.glangType(e, compType),
		},
		Y: y,
	}

	// FIXME: might need to do a conversion here. Handle e.g. interface
	// conversion of (x < 10) as well as conversion of (x + 10).
	// expr = ctx.handleImplicitConversion(e, compType, ctx.typeOf(e), expr)
	return expr
}

// shiftCount translates the count y of a shift x << y or x >> y to the uint64
// that the shift rules of the semantics take, whatever the types of x and y (a
// count of at least x's width shifts every bit out; converting y to x's type
// would truncate it). An unsigned or untyped constant y is converted; a signed
// y goes through go.shiftCount, which panics if it is negative. A count whose
// type is a type parameter is not supported: whether it is signed depends on
// the instantiation.
func (ctx *Ctx) shiftCount(y ast.Expr, yT types.Type) glang.Expr {
	b, ok := yT.Underlying().(*types.Basic)
	if !ok {
		ctx.unsupported(y, "shift count of type %v (not a basic integer type)", yT)
	}
	e := ctx.expr(y)
	if b.Info()&types.IsInteger != 0 && b.Info()&(types.IsUnsigned|types.IsUntyped) == 0 {
		return glang.NewCallExpr(glang.VerbatimExpr("go.shiftCount"), ctx.glangType(y, yT), e)
	}
	return ctx.handleImplicitConversion(y, yT, types.Typ[types.Uint64], e)
}

func (ctx *Ctx) sliceExpr(e *ast.SliceExpr) glang.Expr {
	xT := ctx.typeOf(e.X)
	// A slice of a pointer to an array p is a slice of *p, whose address is p.
	ptrTy, isPtr := underlyingType(xT).(*types.Pointer)
	if isPtr {
		xT = ptrTy.Elem()
	}
	ty := ctx.glangType(e, xT)
	arrayTy, isArray := underlyingType(xT).(*types.Array)

	var lowExpr glang.Expr = glang.Int64Val{Value: glang.IntToZ(0)}
	var highExpr glang.Expr
	var x glang.Expr
	// Go requires an array slice operand to be addressable, so exprAddr is
	// defined here. The result aliases the array, so a loaded copy would be
	// wrong. len of an array is its constant length.
	if isPtr {
		x = ctx.expr(e.X)
		highExpr = glang.Int64Val{Value: glang.IntToZ(arrayTy.Len())}
	} else if isArray {
		x = ctx.exprAddr(e.X)
		highExpr = glang.Int64Val{Value: glang.IntToZ(arrayTy.Len())}
	} else {
		x = ctx.expr(e.X)
		highExpr = glang.NewCallExpr(
			glang.VerbatimExpr("FuncResolve"),
			glang.VerbatimExpr("go.len"), glang.ListExpr{ty}, glang.Tt, glang.IdentExpr("$s"))
	}

	intTy := types.Typ[types.Int]
	if e.Low != nil {
		lowExpr = ctx.exprIntoType(e.Low, intTy)
	}
	if e.High != nil {
		highExpr = ctx.exprIntoType(e.High, intTy)
	}
	if e.Max != nil {
		return glang.LetExpr{
			Names:   []string{"$s"},
			ValExpr: x,
			Cont: glang.NewCallExpr(glang.VerbatimExpr("FullSlice"), ty,
				glang.TupleExpr{glang.IdentExpr("$s"), lowExpr, highExpr, ctx.exprIntoType(e.Max, intTy)}),
		}
	} else {
		return glang.LetExpr{
			Names:   []string{"$s"},
			ValExpr: x,
			Cont: glang.NewCallExpr(glang.VerbatimExpr("Slice"), ty,
				glang.TupleExpr{glang.IdentExpr("$s"), lowExpr, highExpr}),
		}
	}
}

func (ctx *Ctx) unaryExpr(e *ast.UnaryExpr, multipleBindings bool) glang.Expr {
	if e.Op == token.NOT {
		return glang.NotExpr{X: ctx.expr(e.X)}
	}
	if e.Op == token.AND {
		if cl, ok := e.X.(*ast.CompositeLit); ok {
			// e is &T{...} (a composite literal)
			sl := ctx.compositeLiteral(cl)
			return glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"),
				ctx.glangType(cl.Type, ctx.typeOf(e.X)), sl)
		}
		// e is something else
		return ctx.exprAddr(e.X)
	}
	if e.Op == token.ARROW {
		var expr glang.Expr = glang.NewCallExpr(glang.VerbatimExpr("chan.receive"),
			ctx.glangType(e, chanElem(ctx.typeOf(e.X))),
			ctx.expr(e.X))
		if !multipleBindings {
			expr = glang.NewCallExpr(glang.VerbatimExpr("Fst"), expr)
		}
		return expr
	}
	op, ok := gooseLangOps[e.Op]
	if !ok {
		ctx.unsupported(e, "unary expression %s", e.Op)
	}
	ty := ctx.typeOf(e.X)
	expr := glang.UnaryExpr{
		X: ctx.expr(e.X),
		Op: glang.UnaryOp{
			OpId: op,
			Type: ctx.glangType(e.X, ty),
		},
	}
	return ctx.handleImplicitConversion(e, ty, ctx.typeOf(e), expr)
}

func (ctx *Ctx) function(s *ast.Ident) glang.Expr {
	return ctx.functionNamed(s, s.Name)
}

// functionNamed translates the function s as the package-level function name.
func (ctx *Ctx) functionNamed(s *ast.Ident, name string) glang.Expr {
	if ctx.info.ObjectOf(s).Pkg().Path() != ctx.pkgPath {
		ctx.nope(s, "expected function ident to refer to local function")
	}
	if _, ok := ctx.info.ObjectOf(s).(*types.Func); !ok {
		ctx.nope(s, "expected to get a types.Func object for function ident")
	}
	typeArgs := ctx.info.Instances[s].TypeArgs
	return glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
		ctx.termIdent(name),
		glang.ListExpr(ctx.convertTypeArgsToGlang(s, typeArgs)),
		glang.Tt,
	)
}

func (ctx *Ctx) goBuiltin(e *ast.Ident) bool {
	s, ok := ctx.info.Uses[e]
	if !ok {
		return false
	}
	return s.Parent() == types.Universe
}

// if types.Type is an interface that holds a single type, get that type; these
// typically show up as constraints in generic functions, e.g. `T ~[]int`
func getInterfaceSingletonType(t types.Type) (types.Type, bool) {
	if t, ok := t.Underlying().(*types.Interface); ok {
		if t.NumEmbeddeds() == 1 {
			t := t.EmbeddedType(0)
			if t, ok := t.(*types.Union); ok {
				if t.Len() == 1 {
					// singleton union (possibly with term.Tilde() being true)
					term := t.Term(0)
					// the single type in the union is unionT
					unionT := term.Type()
					return unionT, true
				}
			}
		}
	}
	return nil, false
}

// underlyingType returns the underlying type of t, including if t is of an
// singleton interface.
func underlyingType(t types.Type) types.Type {
	if t, ok := getInterfaceSingletonType(t); ok {
		return t.Underlying()
	}
	return t.Underlying()
}

func (ctx *Ctx) builtinIdent(e *ast.Ident) glang.Expr {
	switch e.Name {
	case "nil":
		return glang.VerbatimExpr("UntypedNil")
	case "true":
		return glang.GooseBoolLiteral(true)
	case "false":
		return glang.GooseBoolLiteral(false)
	case "append", "len", "cap", "copy", "delete", "close", "clear", "real", "imag":
		sig := ctx.typeOf(e).(*types.Signature)
		ty := ctx.glangType(e, sig.Params().At(0).Type())
		return glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
			glang.VerbatimExpr("go."+e.Name), glang.ListExpr{ty}, glang.Tt)
	case "new":
		ctx.nope(e, "new should be handled elsewhere")
	case "panic":
		return glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
			glang.VerbatimExpr("go."+e.Name), glang.ListExpr{}, glang.Tt)

	case "min", "max", "print", "println":
		params := ctx.typeOf(e).(*types.Signature).Params()
		var typeArgs glang.ListExpr
		for i := range params.Len() {
			typeArgs = append(typeArgs, ctx.glangType(e, params.At(i).Type()))
		}
		return glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"),
			glang.VerbatimExpr("go."+e.Name), typeArgs, glang.Tt)
	case "iota":
		return ctx.constantLiteral(e)
	case "recover":
		ctx.nope(e, "recover should be handled elsewhere")
	default:
		ctx.unsupported(e, "builtin identifier of type %v", ctx.typeOf(e))
	}
	return nil
}

func (ctx *Ctx) identExpr(e *ast.Ident, multipleBindings bool) glang.Expr {
	// XXX: special case for a manually constructed Ident from select recv clause
	if len(e.Name) > 0 && e.Name[0] == '$' {
		var expr glang.Expr = glang.IdentExpr(e.Name)
		if !multipleBindings {
			expr = glang.NewCallExpr(glang.VerbatimExpr("Fst"), expr)
		}
		return expr
	}

	if ctx.goBuiltin(e) {
		return ctx.builtinIdent(e)
	}

	// check if e refers to a variable,
	obj := ctx.info.ObjectOf(e)
	if constObj, ok := obj.(*types.Const); ok {
		// is a constant
		constE := ctx.termIdent(e.Name)
		return ctx.handleImplicitConversion(e, constObj.Type(), ctx.typeOf(e), constE)
	}
	if _, ok := obj.(*types.Var); ok {
		ctx.nope(e, "variable references should get translated via exprAddr")
	}
	if _, ok := obj.(*types.Func); ok {
		// is a function
		return ctx.function(e)
	}
	ctx.unsupported(e, "unrecognized kind of identifier; not local variable or global function")
	panic("")
}

func (ctx *Ctx) indexExpr(e *ast.IndexExpr, multipleBindings bool) glang.Expr {
	xTy := underlyingType(ctx.typeOf(e.X))
	switch xTy := xTy.(type) {
	case *types.Map:
		if multipleBindings {
			return glang.NewCallExpr(glang.VerbatimExpr("map.lookup2"),
				ctx.glangType(e.X, xTy.Key()),
				ctx.glangType(e.X, xTy.Elem()),
				ctx.expr(e.X),
				ctx.exprIntoType(e.Index, xTy.Key()))
		} else {
			return glang.NewCallExpr(glang.VerbatimExpr("map.lookup1"),
				ctx.glangType(e.X, xTy.Key()),
				ctx.glangType(e.X, xTy.Elem()),
				ctx.expr(e.X),
				ctx.exprIntoType(e.Index, xTy.Key()))
		}
	case *types.Signature:
		// generic arguments are grabbed from go ast, ignore explicit type args
		return ctx.expr(e.X)
	}

	return glang.NewCallExpr(glang.VerbatimExpr("Index"),
		ctx.glangType(e, ctx.typeOf(e.X)),
		glang.TupleExpr{ctx.expr(e.X),
			ctx.exprIntoType(e.Index, types.Typ[types.Int])})
}

func (ctx *Ctx) indexListExpr(e *ast.IndexListExpr) glang.Expr {
	// generic arguments are grabbed from go ast, ignore explicit type args
	return ctx.expr(e.X)
}

func (ctx *Ctx) derefExpr(e ast.Expr) glang.Expr {
	return glang.DerefExpr{
		X:  ctx.expr(e),
		Ty: ctx.glangType(e, ptrElem(ctx.typeOf(e))),
	}
}

func (ctx *Ctx) expr(e ast.Expr) glang.Expr {
	if ctx.info.Types[e].Addressable() {
		return glang.DerefExpr{X: ctx.exprAddr(e), Ty: ctx.glangType(e, ctx.typeOf(e))}
	} else {
		return ctx.exprSpecial(e, false)
	}
}

func (ctx *Ctx) funcLit(e *ast.FuncLit) glang.FuncLit {
	fl := glang.FuncLit{}

	// reset to original value after translating this FuncLit
	defer func(b bool) {
		ctx.usesDefer = b
	}(ctx.usesDefer)
	ctx.usesDefer = false
	defer func(b bool, cell string) {
		ctx.usesRecover = b
		ctx.recoverCell = cell
	}(ctx.usesRecover, ctx.recoverCell)
	ctx.usesRecover = false
	ctx.recoverCell = ""
	if ctx.nextFuncLitDeferred {
		ctx.recoverCell = "$panic"
		if callsRecoverDirectly(ctx.info, e.Body) && ctx.defersRecovering(e.Body) {
			// the literal binds its own `$panic` (wrapFuncBody), so its recover()
			// reads the deferring function's through `$recover`
			ctx.recoverCell = "$recover"
		}
	}
	ctx.nextFuncLitDeferred = false
	recoverCell := ctx.recoverCell

	defer func(oldFuncType *types.Signature) {
		ctx.curFuncType = oldFuncType
	}(ctx.curFuncType)

	ctx.curFuncType = ctx.typeOf(e.Type).(*types.Signature)
	var argTypes []glang.Expr
	fl.Args, argTypes = ctx.paramList(e.Type.Params)
	fl.Body = ctx.blockStmt(e.Body, nil)

	// Create heap-allocated variables for all of the function parameters
	for i, arg := range fl.Args {
		// skip anonymous parameters (which can't be used)
		if arg.Name != "_" && arg.Name != "" {
			fl.Body = glang.LetExpr{
				Names: []string{arg.Name},
				ValExpr: glang.NewCallExpr(
					glang.VerbatimExpr("GoAlloc"),
					argTypes[i], glang.IdentExpr(arg.Name)),
				Cont: fl.Body,
			}
		}
	}
	fl.Body = ctx.wrapFuncBody(fl.Body, e.Type)
	if recoverCell == "$recover" {
		fl.Body = glang.LetExpr{Names: []string{"$recover"}, ValExpr: glang.IdentExpr("$panic"), Cont: fl.Body}
	}

	return fl
}

func (ctx *Ctx) typeAssertExpr(e *ast.TypeAssertExpr, multipleBindings bool) glang.Expr {
	ty := ctx.glangType(e, ctx.typeOf(e.Type))
	if multipleBindings {
		return glang.NewCallExpr(glang.VerbatimExpr("TypeAssert2"),
			ty,
			ctx.expr(e.X),
		)
	}
	return glang.NewCallExpr(glang.VerbatimExpr("TypeAssert"), ty, ctx.expr(e.X))
}

func (ctx *Ctx) exprSpecial(e ast.Expr, multipleBindings bool) glang.Expr {
	if tv := ctx.info.Types[e]; tv.Value != nil {
		if b, ok := tv.Type.Underlying().(*types.Basic); ok && (b.Kind() == types.Float32 || b.Kind() == types.Float64) {
			return ctx.constantLiteral(e)
		}
	}
	switch e := e.(type) {
	case *ast.CallExpr:
		return ctx.callExpr(e)
	case *ast.Ident:
		return ctx.identExpr(e, multipleBindings)
	case *ast.SelectorExpr:
		return ctx.selectorExpr(e)
	case *ast.CompositeLit:
		return ctx.compositeLiteral(e)
	case *ast.BasicLit:
		return ctx.basicLiteral(e)
	case *ast.BinaryExpr:
		return ctx.binExpr(e)
	case *ast.SliceExpr:
		return ctx.sliceExpr(e)
	case *ast.IndexExpr:
		return ctx.indexExpr(e, multipleBindings)
	case *ast.IndexListExpr:
		return ctx.indexListExpr(e)
	case *ast.UnaryExpr:
		return ctx.unaryExpr(e, multipleBindings)
	case *ast.ParenExpr:
		return ctx.expr(e.X)
	case *ast.StarExpr:
		return ctx.derefExpr(e.X)
	case *ast.TypeAssertExpr:
		return ctx.typeAssertExpr(e, multipleBindings)
	case *ast.FuncLit:
		return ctx.funcLit(e)
	default:
		ctx.unsupported(e, "unexpected expr")
	}
	return nil
}

func (ctx *Ctx) stmtList(ss []ast.Stmt, cont glang.Expr) glang.Expr {
	if len(ss) == 0 {
		if cont == nil {
			return glang.DoExpr{Expr: glang.Tt}
		}
		return cont
	}
	var e glang.Expr = nil
	for len(ss) > 0 {
		stmt := ss[len(ss)-1]
		ss = ss[:len(ss)-1]
		e = ctx.stmt(stmt, e)
	}
	return glang.SeqExpr{Expr: e, Cont: cont}
}

func (ctx *Ctx) blockStmt(s *ast.BlockStmt, cont glang.Expr) glang.Expr {
	return ctx.stmtList(s.List, cont)
}

func (ctx *Ctx) switchStmt(s *ast.SwitchStmt, cont glang.Expr) (e glang.Expr) {
	var tagExpr glang.Expr = glang.GooseBoolLiteral(true)

	var tagType types.Type = types.Typ[types.Bool]

	if s.Tag != nil {
		tagType = ctx.typeOf(s.Tag)
		tagExpr = ctx.expr(s.Tag)
	}

	// The translation of each case body. A body that ends in `fallthrough`
	// continues with the next body in the source (including the default case).
	bodies := make([]glang.Expr, len(s.Body.List))
	for i := len(s.Body.List) - 1; i >= 0; i-- {
		body := s.Body.List[i].(*ast.CaseClause).Body
		var cont glang.Expr
		if n := len(body); n > 0 {
			if b, ok := body[n-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				body, cont = body[:n-1], bodies[i+1]
			}
		}
		bodies[i] = ctx.stmtList(body, cont)
	}

	// Get default handler (if it exists)
	e = glang.DoExpr{Expr: glang.Tt}
	for i, c := range s.Body.List {
		if c := c.(*ast.CaseClause); c.List == nil {
			e = bodies[i]
		}
	}

	for i := len(s.Body.List) - 1; i >= 0; i-- {
		c := s.Body.List[i].(*ast.CaseClause)
		if c.List == nil {
			// default case already handled
			continue
		}

		getCond := func(i int) glang.Expr {
			t := ctx.typeOf(c.List[i])
			eqType := ctx.typeJoin(c.List[i], t, tagType)
			return glang.BinaryExpr{
				X: ctx.handleImplicitConversion(c.List[i], tagType, eqType, glang.IdentExpr("$sw")),
				Op: glang.BinOp{
					OpId: glang.OpEquals,
					Type: ctx.glangType(c.List[i], eqType),
				},
				Y: ctx.handleImplicitConversion(c.List[i], t, eqType, ctx.expr(c.List[i])),
			}
		}

		cond := getCond(0)
		for i := 1; i < len(c.List); i++ {
			cond = glang.BinaryExpr{
				Op: glang.BinOp{
					OpId: glang.OpLOr,
					Type: glang.VerbatimExpr("go.bool"),
				},
				X: getCond(i), Y: cond}
		}

		e = glang.IfExpr{
			Cond: cond,
			Then: bodies[i],
			Else: e,
		}
	}

	e = glang.LetExpr{Names: []string{"$sw"}, ValExpr: tagExpr, Cont: e}

	if s.Init != nil {
		e = glang.ParenExpr{Inner: ctx.stmt(s.Init, e)}
	}
	if breaksOut(s.Body) {
		e = glang.CatchBreakExpr{Body: e}
	}

	e = glang.SeqExpr{Expr: e, Cont: cont}
	return
}

func (ctx *Ctx) ifStmt(s *ast.IfStmt, cont glang.Expr) glang.Expr {
	var elseExpr glang.Expr = glang.DoExpr{Expr: glang.Tt}
	if s.Else != nil {
		elseExpr = ctx.stmt(s.Else, nil)
	}
	var ife glang.Expr = glang.IfExpr{
		Cond: ctx.handleImplicitConversion(s.Cond, ctx.typeOf(s.Cond), types.Typ[types.Bool], ctx.expr(s.Cond)),
		Then: ctx.blockStmt(s.Body, nil),
		Else: elseExpr,
	}

	if s.Init != nil {
		ife = glang.ParenExpr{Inner: ctx.stmt(s.Init, ife)}
	}
	return glang.SeqExpr{Expr: ife, Cont: cont}
}

// loopVarEscapes reports whether a variable v declared by a loop whose
// condition, body and post statement are nodes may be observed to be a new
// variable in each iteration (as Go specifies) rather than one variable shared
// by all iterations: whether nodes capture v in a function literal or take its
// address, or that of a field or array element of it (with &, by slicing an
// array, or by selecting a method with a pointer receiver). Otherwise every use
// of v loads or stores the current iteration's variable, and a shared variable
// behaves the same.
func (ctx *Ctx) loopVarEscapes(v types.Object, nodes ...ast.Node) bool {
	// root is the variable whose storage e is part of: e itself, or a field or
	// array element of it
	var root func(e ast.Expr) types.Object
	root = func(e ast.Expr) types.Object {
		switch e := e.(type) {
		case *ast.ParenExpr:
			return root(e.X)
		case *ast.Ident:
			return ctx.info.ObjectOf(e)
		case *ast.SelectorExpr:
			if sel := ctx.info.Selections[e]; sel != nil && sel.Kind() == types.FieldVal && !sel.Indirect() {
				return root(e.X)
			}
		case *ast.IndexExpr:
			if _, ok := ctx.typeOf(e.X).Underlying().(*types.Array); ok {
				return root(e.X)
			}
		}
		return nil
	}
	escapes := false
	for _, n := range nodes {
		if n == nil {
			continue
		}
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				ast.Inspect(n, func(n ast.Node) bool {
					id, ok := n.(*ast.Ident)
					escapes = escapes || ok && ctx.info.Uses[id] == v
					return !escapes
				})
				return false
			case *ast.UnaryExpr:
				escapes = escapes || n.Op == token.AND && root(n.X) == v
			case *ast.SliceExpr:
				_, isArray := ctx.typeOf(n.X).Underlying().(*types.Array)
				escapes = escapes || isArray && root(n.X) == v
			case *ast.SelectorExpr:
				if sel := ctx.info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal {
					_, ptrRecv := sel.Obj().Type().(*types.Signature).Recv().Type().(*types.Pointer)
					_, ptrX := ctx.typeOf(n.X).Underlying().(*types.Pointer)
					escapes = escapes || ptrRecv && !ptrX && root(n.X) == v
				}
			}
			return !escapes
		})
	}
	return escapes
}

// loopBody translates the body of a for or range statement; with a label L,
// `break L` and `continue L` in it end the iteration as `break` and `continue`.
func (ctx *Ctx) loopBody(body *ast.BlockStmt, label *ast.Ident) glang.Expr {
	e := ctx.blockStmt(body, nil)
	if label != nil {
		e = glang.CatchLabelExpr{Label: label.Name, Body: e}
	}
	return e
}

// forStmt translates a for statement with the label label (nil if none).
func (ctx *Ctx) forStmt(s *ast.ForStmt, label *ast.Ident, cont glang.Expr) glang.Expr {
	var cond glang.Expr = glang.GooseBoolLiteral(true)
	if s.Cond != nil {
		cond = ctx.expr(s.Cond)
	}
	var post glang.Expr = glang.Tt
	if s.Post != nil {
		post = ctx.stmt(s.Post, nil)
	}
	body := ctx.loopBody(s.Body, label)

	// Each iteration has its own copy of each variable x the init statement
	// declares, which matters only if the loop captures x or takes its address
	// (loopVarEscapes). Then the cell `$iter_x` holds the address of the
	// current iteration's copy: the condition and body load it as x, and the
	// post statement first replaces it by a copy (the Go spec: the next
	// iteration's variable is declared, with the current value, before the
	// post statement) and runs with the copy as x.
	var cells []*ast.Ident
	if init, ok := s.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
		for _, lhs := range init.Lhs {
			if x := lhs.(*ast.Ident); x.Name != "_" &&
				ctx.loopVarEscapes(ctx.info.Defs[x], s.Cond, s.Post, s.Body) {
				ctx.perIterationLoopVar(x)
				cells = append(cells, x)
			}
		}
	}
	for _, x := range slices.Backward(cells) {
		t := ctx.glangType(x, ctx.typeOf(x))
		ptrT := ctx.glangType(x, types.NewPointer(ctx.typeOf(x)))
		cell := glang.IdentExpr("$iter_" + x.Name)
		load := glang.DerefExpr{X: cell, Ty: ptrT}
		cond = glang.LetExpr{Names: []string{x.Name}, ValExpr: load, Cont: cond}
		body = glang.LetExpr{Names: []string{x.Name}, ValExpr: load, Cont: body}
		post = glang.LetExpr{Names: []string{x.Name},
			ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"), t, glang.DerefExpr{X: load, Ty: t}),
			Cont:    glang.NewDoSeq(glang.StoreStmt{Dst: cell, Ty: ptrT, X: glang.IdentExpr(x.Name)}, post)}
	}
	var e glang.Expr = glang.ForLoopExpr{Cond: cond, Post: post, Body: body}
	for _, x := range slices.Backward(cells) {
		e = glang.LetExpr{Names: []string{"$iter_" + x.Name},
			ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"),
				ctx.glangType(x, types.NewPointer(ctx.typeOf(x))), glang.IdentExpr(x.Name)),
			Cont: e}
	}
	if s.Init != nil {
		e = glang.ParenExpr{Inner: ctx.stmt(s.Init, e)}
	}
	return glang.SeqExpr{Expr: e, Cont: cont}
}

// staticArrayLen reports whether the type t of a range expression is an array
// or a pointer to one, so that its length is constant (Go spec, "Length and
// capacity"). A type parameter whose core type is an array is not: Go evaluates
// the expression (`range *q` with `q *A`, `A ~[3]int`, panics if `q` is nil).
func staticArrayLen(t types.Type) bool {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	_, ok := t.Underlying().(*types.Array)
	return ok
}

// rangeIterTypes returns the types of the iteration values of a range over a
// value of type t (Go spec, "For statements with range clause"), nil for a value
// it does not have. An untyped constant n counts as an int.
func rangeIterTypes(t types.Type) (key, value types.Type) {
	u := underlyingType(t)
	if p, ok := u.(*types.Pointer); ok {
		u = underlyingType(p.Elem())
	}
	switch u := u.(type) {
	case *types.Map:
		return u.Key(), u.Elem()
	case *types.Slice:
		return types.Typ[types.Int], u.Elem()
	case *types.Array:
		return types.Typ[types.Int], u.Elem()
	case *types.Chan:
		return u.Elem(), nil
	case *types.Signature:
		yield := u.Params().At(0).Type().Underlying().(*types.Signature).Params()
		if yield.Len() > 0 {
			key = yield.At(0).Type()
		}
		if yield.Len() > 1 {
			value = yield.At(1).Type()
		}
		return key, value
	case *types.Basic:
		if u.Info()&types.IsString != 0 {
			return types.Typ[types.Int], types.Typ[types.Int32]
		}
		if u.Info()&types.IsUntyped != 0 {
			return types.Typ[types.Int], nil
		}
		return t, nil
	}
	return nil, nil
}

// rangeStmt translates a range statement with the label label (nil if none).
func (ctx *Ctx) rangeStmt(s *ast.RangeStmt, label *ast.Ident) glang.Expr {
	if n, msg, bad := modelcheck.Range(ctx.info, s); bad {
		ctx.unsupported(n, "%s", msg)
	}
	// Each iteration has its own iteration variables. A variable the loop
	// declares is allocated in the body if the body captures it or takes its
	// address (loopVarEscapes), and otherwise once, before the loop.
	recoverCell := ctx.recoverCell
	if _, ok := ctx.typeOf(s.X).Underlying().(*types.Signature); ok {
		// recover() in the body of a range over a function returns nil in Go
		ctx.recoverCell = ""
	}
	body := ctx.loopBody(s.Body, label)
	ctx.recoverCell = recoverCell
	var shared []*ast.Ident
	keyT, valueT := rangeIterTypes(ctx.typeOf(s.X))
	for _, kv := range []struct {
		x ast.Expr
		v string
		t types.Type
	}{{s.Key, "$key", keyT}, {s.Value, "$value", valueT}} {
		x, _ := kv.x.(*ast.Ident)
		switch {
		case kv.x == nil:
		case s.Tok == token.DEFINE && x.Name != "_" && ctx.loopVarEscapes(ctx.info.Defs[x], s.Body):
			ctx.perIterationLoopVar(x)
			body = glang.LetExpr{Names: []string{x.Name},
				ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"),
					ctx.glangType(x, ctx.typeOf(x)), glang.IdentExpr(kv.v)),
				Cont: body}
		default:
			if s.Tok == token.DEFINE && x.Name != "_" {
				shared = append(shared, x)
			}
			body = ctx.assignFromTo(kv.x,
				ctx.handleImplicitConversion(kv.x, kv.t, ctx.typeOf(kv.x), glang.IdentExpr(kv.v)), body)
		}
	}

	// Go evaluates the range expression, except when the loop has no value
	// variable and its length is constant: an array, or pointer to one, with no
	// calls or receives. Evaluating it could then only panic (`range *p` with
	// `p` nil), so goose does not either; nor is it read. The length is constant
	// only if the expression's own type is an array or a pointer to one
	// (staticArrayLen), not a type parameter whose core type is.
	evalRange := true
	var e glang.Expr
	// underlyingType: a type parameter whose constraint has a single (core)
	// type ranges over that type (`for k, v := range m` with `M ~map[K]V`)
	t := underlyingType(ctx.typeOf(s.X))
	ptr, isPtr := t.(*types.Pointer)
	if isPtr {
		t = underlyingType(ptr.Elem())
	}
	switch t := t.(type) {
	case *types.Map:
		e = glang.ForRangeMapExpr{
			KeyType:  ctx.glangType(s.X, t.Key()),
			ElemType: ctx.glangType(s.X, t.Elem()),
			Map:      glang.IdentExpr("$range"),
			Body:     body,
		}
	case *types.Slice:
		e = glang.ForRangeSliceExpr{
			Slice: glang.IdentExpr("$range"),
			Ty:    ctx.glangType(s.X, sliceElem(ctx.typeOf(s.X))),
			Body:  body,
		}
	case *types.Signature:
		// `for k, v := range f`: the body runs in each call of the yield
		// function that f receives, which has at most two parameters
		e = glang.ForRangeFuncExpr{
			Arity: t.Params().At(0).Type().Underlying().(*types.Signature).Params().Len(),
			Func:  glang.IdentExpr("$range"),
			Body:  body,
		}
	case *types.Chan:
		e = glang.ForRangeChanExpr{
			Chan: glang.IdentExpr("$range"),
			Elem: ctx.glangType(s.X, chanElem(ctx.typeOf(s.X))),
			Body: body,
		}
	case *types.Array:
		arr := glang.ForRangeArrayExpr{
			Len:  t.Len(),
			Elem: ctx.glangType(s.X, t.Elem()),
			Ptr:  isPtr,
			Body: body,
		}
		if s.Value != nil {
			arr.Array = glang.IdentExpr("$range")
		} else if staticArrayLen(ctx.typeOf(s.X)) {
			evalRange = false
			ast.Inspect(s.X, func(n ast.Node) bool {
				_, isCall := n.(*ast.CallExpr)
				u, ok := n.(*ast.UnaryExpr)
				evalRange = evalRange || isCall || ok && u.Op == token.ARROW
				return !evalRange
			})
		}
		e = arr
	case *types.Basic:
		if !isPtr && t.Info()&types.IsString != 0 {
			e = glang.ForRangeStringExpr{String: glang.IdentExpr("$range"), Body: body}
			break
		}
		// `for i := range n` (Go 1.22): `n`, of an integer type (an untyped
		// constant counts as an `int`), is evaluated once (`$range`), and the
		// iterations bind `$key` to `0`, `1`, ..., `n - 1` (none if `n <= 0`),
		// counted in a cell `$range_i` of that type: the three-clause loop
		// `for $range_i := 0; $range_i < $range; $range_i++`.
		_, isTypeParam := ctx.typeOf(s.X).(*types.TypeParam)
		if isPtr || t.Info()&types.IsInteger == 0 || isTypeParam {
			ctx.unsupported(s, "range over %v (only integers, strings, functions, maps, slices, channels and arrays are supported; not a type parameter of integer core type)", t)
			return nil
		}
		nT := ctx.typeOf(s.X)
		if t.Info()&types.IsUntyped != 0 {
			nT = types.Typ[types.Int]
		}
		ty := ctx.glangType(s.X, nT)
		var one glang.Expr
		switch nT.Underlying().(*types.Basic).Kind() {
		case types.Uint64, types.Int64, types.Int, types.Uint:
			one = glang.Int64Val{Value: glang.ZLiteral{Value: big.NewInt(1)}}
		case types.Uint32, types.Int32:
			one = glang.Int32Val{Value: glang.ZLiteral{Value: big.NewInt(1)}}
		case types.Uint8, types.Int8:
			one = glang.Int8Val{Value: glang.ZLiteral{Value: big.NewInt(1)}}
		default:
			ctx.unsupported(s, "range over %v", t)
			return nil
		}
		cell := glang.IdentExpr("$range_i")
		load := glang.DerefExpr{X: cell, Ty: ty}
		e = glang.LetExpr{
			Names: []string{"$range_i"},
			ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"), ty,
				glang.NewCallExpr(glang.VerbatimExpr("GoZeroVal"), ty, glang.Tt)),
			Cont: glang.ForLoopExpr{
				Cond: glang.BinaryExpr{X: load,
					Op: glang.BinOp{OpId: glang.OpLessThan, Type: ty}, Y: glang.IdentExpr("$range")},
				Post: glang.NewDoSeq(glang.StoreStmt{Dst: cell, Ty: ty,
					X: glang.BinaryExpr{X: load, Op: glang.BinOp{OpId: glang.OpPlus, Type: ty}, Y: one}},
					glang.Tt),
				Body: glang.LetExpr{Names: []string{"$key"}, ValExpr: load, Cont: body},
			},
		}
		if t.Info()&types.IsUntyped != 0 {
			// bind `$range` to the constant as an `int`
			evalRange = false
			e = glang.LetExpr{Names: []string{"$range"},
				ValExpr: ctx.handleImplicitConversion(s.X, ctx.typeOf(s.X), nT, ctx.expr(s.X)), Cont: e}
		}
	default:
		ctx.unsupported(s, "range over %v (only integers, strings, functions, maps, slices, channels and arrays are supported)", t)
		return nil
	}

	for _, x := range shared {
		t := ctx.glangType(x, ctx.typeOf(x))
		e = glang.LetExpr{
			Names: []string{x.Name},
			ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"), t,
				glang.NewCallExpr(glang.VerbatimExpr("GoZeroVal"), t, glang.Tt)),
			Cont: e,
		}
	}
	if s.Tok == token.DEFINE {
		e = glang.ParenExpr{Inner: e}
	}
	if evalRange {
		e = glang.LetExpr{
			Names:   []string{"$range"},
			ValExpr: ctx.expr(s.X),
			Cont:    e,
		}
	}
	return e
}

func (ctx *Ctx) defineStmt(s *ast.AssignStmt, cont glang.Expr) glang.Expr {
	// Allocate everything that's new in this define stmt after the right-hand
	// sides are evaluated: Go evaluates them before the new names are in scope, so
	// in `x := x` the right-hand side reads the outer `x`.
	return ctx.assignStmtWith(s, func(e glang.Expr) glang.Expr {
		for _, lhsExpr := range s.Lhs {
			if ident, ok := lhsExpr.(*ast.Ident); ok {
				if _, ok := ctx.info.Defs[ident]; ok { // if this identifier is defining something
					if ident.Name == "_" {
						continue
					}
					t := ctx.glangType(ident, ctx.info.TypeOf(ident))
					e = glang.LetExpr{
						Names: []string{ident.Name},
						ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"), t,
							glang.NewCallExpr(glang.VerbatimExpr("GoZeroVal"), t, glang.Tt)),
						Cont: e,
					}
				}
			} else {
				ctx.nope(lhsExpr, "defining a non-identifier")
			}
		}
		return e
	}, cont)
}

func (ctx *Ctx) varSpec(s *ast.ValueSpec, cont glang.Expr) glang.Expr {
	var lhs []ast.Expr
	for _, l := range s.Names {
		lhs = append(lhs, l)
	}
	return ctx.defineStmt(&ast.AssignStmt{Lhs: lhs, Rhs: s.Values}, cont)
}

// varDeclStmt translates declarations within functions
func (ctx *Ctx) varDeclStmt(s *ast.DeclStmt, cont glang.Expr) glang.Expr {
	decl, ok := s.Decl.(*ast.GenDecl)
	if !ok {
		ctx.noExample(s, "declaration that is not a GenDecl")
	}
	if decl.Tok == token.TYPE {
		// translated with the package-level types (see Ctx.decl)
		if cont == nil {
			return glang.DoExpr{Expr: glang.Tt}
		}
		return cont
	}
	if decl.Tok == token.CONST {
		var expr glang.Expr = cont
		for _, spec := range slices.Backward(decl.Specs) {
			expr = ctx.functionConstSpec(spec.(*ast.ValueSpec), expr)
		}
		return expr
	}
	if decl.Tok == token.VAR {
		var expr glang.Expr = cont
		// TODO: shouldn't this range be reversed?
		for _, spec := range decl.Specs {
			// guaranteed to be a *Ast.ValueSpec due to decl.Tok
			//
			// https://golang.org/pkg/go/ast/#GenDecl
			// TODO: handle TypeSpec
			expr = ctx.varSpec(spec.(*ast.ValueSpec), expr)
		}
		return expr
	}
	ctx.nope(s, "declaration %v within a function (not a type, const, or var)", decl.Tok)
	return nil
}

func (ctx *Ctx) getIndexType(n locatable, t types.Type) types.Type {
	switch t := underlyingType(t).(type) {
	case *types.Slice:
		return types.Typ[types.Int]
	case *types.Map:
		return t.Key()
	case *types.Array:
		return types.Typ[types.Int]
	}
	ctx.unsupported(n, "unexpected type for indexing")
	return nil
}

// Returns the address of the given expression.
// Requires that e is actually addressable
func (ctx *Ctx) exprAddr(e ast.Expr) glang.Expr {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return ctx.exprAddr(e.X)
	case *ast.Ident:
		obj := ctx.info.ObjectOf(e)
		if v, ok := obj.(*types.Var); ok {
			if obj.Pkg().Scope() == obj.Parent() {
				ctx.checkNotSkipped(e, v)
				return glang.NewCallExpr(glang.VerbatimExpr("GlobalVarAddr"),
					ctx.termIdent(e.Name),
					glang.Tt,
				)
			} else {
				return glang.IdentExpr(e.Name)
			}
		} else {
			ctx.unsupported(e, "exprAddr of ident that is not a var")
		}
	case *ast.IndexExpr:
		targetTy := ctx.typeOf(e.X)
		// IndexRef of a slice takes the slice value, of an array the
		// array's address
		var target glang.Expr
		switch t := underlyingType(targetTy).(type) {
		case *types.Array:
			target = ctx.exprAddr(e.X)
		case *types.Pointer:
			// p[i] for p a pointer to an array indexes *p
			if _, ok := underlyingType(t.Elem()).(*types.Array); ok {
				targetTy = t.Elem()
			}
			target = ctx.expr(e.X)
		default:
			target = ctx.expr(e.X)
		}
		return glang.NewCallExpr(glang.VerbatimExpr("IndexRef"),
			ctx.glangType(e, targetTy),
			glang.TupleExpr{target,
				ctx.exprIntoType(e.Index, ctx.getIndexType(e.Index, targetTy))})
	case *ast.StarExpr:
		return ctx.expr(e.X)
	case *ast.SelectorExpr:
		return ctx.selectorExprAddr(e)
	default:
		ctx.unsupported(e, "address of unknown expression")
	}
	return nil
}

func (ctx *Ctx) exprIntoType(e ast.Expr, target types.Type) glang.Expr {
	return ctx.handleImplicitConversion(e, ctx.typeOf(e), target, ctx.expr(e))
}

func (ctx *Ctx) assignFromTo(lhs ast.Expr, rhs glang.Expr, cont glang.Expr) glang.Expr {
	// lhs should either be a map index expression, or is addressable
	switch lhs := lhs.(type) {
	case *ast.Ident:
		if lhs.Name == "_" {
			return glang.NewDoSeq(rhs, cont)
		}
	case *ast.IndexExpr:
		targetTy := ctx.typeOf(lhs.X)
		switch t := underlyingType(targetTy).(type) {
		case *types.Map:
			return glang.NewDoSeq(glang.NewCallExpr(glang.VerbatimExpr("map.insert"),
				ctx.glangType(lhs.Index, t.Key()),
				ctx.expr(lhs.X),
				ctx.exprIntoType(lhs.Index, t.Key()),
				rhs), cont)
		}
	}

	return glang.NewDoSeq(glang.StoreStmt{
		Dst: ctx.exprAddr(lhs),
		X:   rhs,
		Ty:  ctx.glangType(lhs, ctx.typeOf(lhs)),
	}, cont)
}

// This handles conversions arising from the notion of "assignability" in the Go spec.
func (ctx *Ctx) handleImplicitConversion(n locatable, from, to types.Type, e glang.Expr) glang.Expr {
	if to == nil {
		// This happens when the LHS is `_`
		return e
	}
	if from == nil {
		ctx.unsupported(n, "implicit conversion: don't know from type")
	}
	_, fromTypeParam := types.Unalias(from).(*types.TypeParam)
	if types.Identical(from, to) || !fromTypeParam && types.Identical(from.Underlying(), to.Underlying()) {
		return e
	} else {
		return glang.NewCallExpr(glang.VerbatimExpr("Convert"),
			ctx.glangType(n, from), ctx.glangType(n, to), e)
	}
}

// bindLhs evaluates the operands of the assignment target lhs once: lets
// (innermost first) binds them to $l<i>, or $lm<i> and $lk<i> for a map, and
// read and store use the target so bound. A variable has no operands.
func (ctx *Ctx) bindLhs(i int, lhs ast.Expr) (lets []glang.LetExpr, read func() glang.Expr, store func(rhs, cont glang.Expr) glang.Expr) {
	lhs = ast.Unparen(lhs)
	if _, ok := lhs.(*ast.Ident); ok {
		return nil, func() glang.Expr { return ctx.expr(lhs) },
			func(rhs, cont glang.Expr) glang.Expr { return ctx.assignFromTo(lhs, rhs, cont) }
	}
	ty := ctx.glangType(lhs, ctx.typeOf(lhs))
	if ix, ok := lhs.(*ast.IndexExpr); ok {
		if mapTy, ok := underlyingType(ctx.typeOf(ix.X)).(*types.Map); ok {
			m, k := fmt.Sprintf("$lm%d", i), fmt.Sprintf("$lk%d", i)
			keyTy := ctx.glangType(ix.Index, mapTy.Key())
			return []glang.LetExpr{
					{Names: []string{k}, ValExpr: ctx.exprIntoType(ix.Index, mapTy.Key())},
					{Names: []string{m}, ValExpr: ctx.expr(ix.X)},
				}, func() glang.Expr {
					return glang.NewCallExpr(glang.VerbatimExpr("map.lookup1"),
						keyTy, ty, glang.IdentExpr(m), glang.IdentExpr(k))
				}, func(rhs, cont glang.Expr) glang.Expr {
					return glang.NewDoSeq(glang.NewCallExpr(glang.VerbatimExpr("map.insert"),
						keyTy, glang.IdentExpr(m), glang.IdentExpr(k), rhs), cont)
				}
		}
	}
	l := fmt.Sprintf("$l%d", i)
	return []glang.LetExpr{{Names: []string{l}, ValExpr: ctx.exprAddr(lhs)}},
		func() glang.Expr { return glang.DerefExpr{X: glang.IdentExpr(l), Ty: ty} },
		func(rhs, cont glang.Expr) glang.Expr {
			return glang.NewDoSeq(glang.StoreStmt{Dst: glang.IdentExpr(l), X: rhs, Ty: ty}, cont)
		}
}

// updateLhs assigns update(x) to lhs, where x is lhs's value.
func (ctx *Ctx) updateLhs(lhs ast.Expr, update func(x glang.Expr) glang.Expr, cont glang.Expr) glang.Expr {
	lets, read, store := ctx.bindLhs(0, lhs)
	return letAll(lets, store(update(read()), cont))
}

// letAll wraps the bindings lets, innermost first, around e.
func letAll(lets []glang.LetExpr, e glang.Expr) glang.Expr {
	for _, l := range lets {
		l.Cont = e
		e = l
	}
	return e
}

func (ctx *Ctx) assignStmt(s *ast.AssignStmt, cont glang.Expr) glang.Expr {
	return ctx.assignStmtWith(s, func(e glang.Expr) glang.Expr { return e }, cont)
}

// assignStmtWith is assignStmt with scope wrapped around the assignments, after
// the right-hand sides are evaluated; see defineStmt.
func (ctx *Ctx) assignStmtWith(s *ast.AssignStmt, scope func(glang.Expr) glang.Expr, cont glang.Expr) glang.Expr {
	if n, msg, bad := modelcheck.Assign(ctx.info, ctx.locals, s); bad {
		ctx.unsupported(n, "%s", msg)
	}
	e := cont
	if len(s.Rhs) == 0 {
		return scope(e)
	}

	// Execute assignments left-to-right. With several left-hand sides, Go
	// evaluates their index and indirection operands before any assignment
	// (bindLhs).
	multi := len(s.Lhs) > 1
	var lhsLets []glang.LetExpr
	for i := len(s.Lhs); i > 0; i-- {
		lhs, rhs := s.Lhs[i-1], glang.IdentExpr(fmt.Sprintf("$r%d", i-1))
		if !multi {
			e = ctx.assignFromTo(lhs, rhs, e)
			continue
		}
		lets, _, store := ctx.bindLhs(i-1, lhs)
		lhsLets = append(lhsLets, lets...)
		e = store(rhs, e)
	}
	e = scope(e)

	// Determine RHS types, specially handling multiple returns from a function call.
	var rhsTypes []types.Type
	for i := 0; i < len(s.Rhs); i++ {
		t := ctx.typeOf(s.Rhs[i])
		if tuple, ok := t.(*types.Tuple); ok {
			for i := range tuple.Len() {
				rhsTypes = append(rhsTypes, tuple.At(i).Type())
			}
		} else {
			rhsTypes = append(rhsTypes, t)
		}
	}

	// collect the RHS expressions
	var rhsExprs []glang.Expr
	if len(s.Rhs) == len(s.Lhs) {
		for _, rhs := range s.Rhs {
			rhsExprs = append(rhsExprs, ctx.expr(rhs))
		}
	} else {
		// RHS is a function call returning multiple things. Will introduce
		// extra let bindings to destructure those multiple returns.
		for i := range s.Lhs {
			rhsExprs = append(rhsExprs, glang.IdentExpr(fmt.Sprintf("$ret%d", i)))
		}
	}

	// Let bindings for RHSs including conversions
	for i := len(s.Lhs); i > 0; i-- {
		e = glang.LetExpr{
			Names: []string{fmt.Sprintf("$r%d", i-1)},
			ValExpr: ctx.handleImplicitConversion(s.Lhs[i-1], rhsTypes[i-1],
				ctx.typeOf(s.Lhs[i-1]), rhsExprs[i-1]),
			Cont: e,
		}
	}

	// Extra let bindings in case RHS is a multiple-returning function
	if len(s.Rhs) != len(s.Lhs) && len(s.Lhs) > 0 {
		var n []string
		for i := range s.Lhs {
			n = append(n, fmt.Sprintf("$ret%d", i))
		}
		e = glang.LetExpr{
			Names:   n,
			ValExpr: ctx.exprSpecial(s.Rhs[0], true),
			Cont:    e,
		}
	}

	// the left-hand operands are evaluated first, in order ($l0 outermost)
	return letAll(lhsLets, e)
}

func (ctx *Ctx) assignOpStmt(s *ast.AssignStmt, cont glang.Expr) glang.Expr {
	// map the assign version to the binary operator
	assignOps := map[token.Token]token.Token{
		token.ADD_ASSIGN: token.ADD,
		token.SUB_ASSIGN: token.SUB,
		token.MUL_ASSIGN: token.MUL,
		token.QUO_ASSIGN: token.QUO,
		token.REM_ASSIGN: token.REM,

		token.AND_ASSIGN:     token.AND,
		token.AND_NOT_ASSIGN: token.AND_NOT,
		token.OR_ASSIGN:      token.OR,
		token.XOR_ASSIGN:     token.XOR,
		token.SHL_ASSIGN:     token.SHL,
		token.SHR_ASSIGN:     token.SHR,
	}
	op, ok := assignOps[s.Tok]
	if !ok {
		ctx.unsupported(s, "unsupported assign+update operation %v", s.Tok)
	}
	e := &ast.BinaryExpr{X: s.Lhs[0], Op: op, Y: s.Rhs[0]}
	return ctx.updateLhs(s.Lhs[0], func(x glang.Expr) glang.Expr {
		return ctx.binExprWith(e, func() glang.Expr { return x })
	}, cont)
}

func (ctx *Ctx) incDecStmt(stmt *ast.IncDecStmt, cont glang.Expr) glang.Expr {
	opId := glang.OpPlus
	if stmt.Tok == token.DEC {
		opId = glang.OpMinus
	}
	op := glang.BinOp{
		OpId: opId,
		Type: ctx.glangType(stmt.X, ctx.typeOf(stmt.X)),
	}

	one := glang.ZLiteral{Value: big.NewInt(1)}
	var y glang.Expr

	switch t := ctx.typeOf(stmt.X).Underlying().(type) {
	case *types.Basic:
		switch t.Kind() {
		case types.Uint64, types.Int64, types.Int, types.Uint:
			y = glang.Int64Val{Value: one}
		case types.Uint32, types.Int32:
			y = glang.Int32Val{Value: one}
		case types.Uint16, types.Int16:
			y = glang.Int16Val{Value: one}
		case types.Uint8, types.Int8:
			y = glang.Int8Val{Value: one}
		// a float's 1 is the bit pattern of 1.0, as constantLiteral emits a typed float constant
		case types.Float64:
			y = glang.Int64Val{Value: glang.ZLiteral{Value: new(big.Int).SetUint64(math.Float64bits(1))}}
		case types.Float32:
			y = glang.Int32Val{Value: glang.ZLiteral{Value: new(big.Int).SetUint64(uint64(math.Float32bits(1)))}}
		default:
			ctx.unsupported(stmt.X, "inc or dec statement with unsupported type %v", ctx.typeOf(stmt.X))
		}
	default:
		ctx.unsupported(stmt.X, "inc or dec statement with unsupported type %v", ctx.typeOf(stmt.X))
	}
	return ctx.updateLhs(stmt.X, func(x glang.Expr) glang.Expr {
		return glang.BinaryExpr{X: x, Op: op, Y: y}
	}, cont)
}

func (ctx *Ctx) branchStmt(s *ast.BranchStmt, cont glang.Expr) glang.Expr {
	if s.Tok == token.GOTO {
		ctx.unsupported(s, "goto")
	}
	if s.Label != nil {
		if s.Tok == token.CONTINUE {
			return glang.SeqExpr{Expr: glang.ContinueToExpr{Label: s.Label.Name}, Cont: cont}
		}
		if s.Tok == token.BREAK {
			return glang.SeqExpr{Expr: glang.BreakToExpr{Label: s.Label.Name}, Cont: cont}
		}
	}
	if s.Tok == token.CONTINUE {
		return glang.SeqExpr{Expr: glang.ContinueExpr{}, Cont: cont}
	}
	if s.Tok == token.BREAK {
		return glang.SeqExpr{Expr: glang.BreakExpr{}, Cont: cont}
	}
	ctx.noExample(s, "unexpected control flow %v in loop", s.Tok)
	return nil
}

// breaksOut reports whether the body of a switch, type switch or select
// statement has a `break` that ends that statement (one not inside a nested
// loop, switch, select or function literal).
func breaksOut(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt,
			*ast.SelectStmt, *ast.FuncLit:
			return false
		case *ast.BranchStmt:
			if n.Tok == token.BREAK && n.Label == nil {
				found = true
			}
		}
		return !found
	})
	return found
}

// labeledStmt translates a for, range, switch, type switch or select statement
// with a label L, the target of `break L` and `continue L` in it.
func (ctx *Ctx) labeledStmt(s *ast.LabeledStmt, cont glang.Expr) glang.Expr {
	switch stmt := s.Stmt.(type) {
	case *ast.ForStmt:
		return ctx.forStmt(stmt, s.Label, cont)
	case *ast.RangeStmt:
		return glang.SeqExpr{Expr: ctx.rangeStmt(stmt, s.Label), Cont: cont}
	case *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
		return glang.SeqExpr{
			Expr: glang.CatchBreakExpr{Body: glang.CatchLabelExpr{Label: s.Label.Name, Body: ctx.stmt(stmt, nil)}},
			Cont: cont,
		}
	}
	ctx.unsupported(s, "label on a statement other than for, range, switch or select")
	return nil
}

func (ctx *Ctx) goStmt(e *ast.GoStmt, cont glang.Expr) glang.Expr {
	var expr glang.Expr = glang.NewDoSeq(glang.SpawnExpr{Body: glang.NewCallExpr(
		glang.IdentExpr("$go"),
		ctx.callArgs(e.Call)...,
	)}, cont)

	expr = glang.LetExpr{
		Names:   []string{"$go"},
		ValExpr: ctx.expr(e.Call.Fun),
		Cont:    expr,
	}

	expr = ctx.callExprPrelude(e.Call, expr)

	return expr
}

// callsRecoverDirectly reports whether body calls the builtin recover() outside
// any nested function literal.
func callsRecoverDirectly(info *types.Info, body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if id, ok := n.Fun.(*ast.Ident); ok && id.Name == "recover" &&
				info.Types[n.Fun].IsBuiltin() {
				found = true
			}
		}
		return !found
	})
	return found
}

// resultCell is the variable holding the function's result i: as in Go, a
// return statement assigns the results, and the function returns their values
// once its deferred functions have run (wrapFuncBody).
func resultCell(i int) glang.IdentExpr {
	return glang.IdentExpr(fmt.Sprintf("$res%d", i))
}

// defersRecovering reports whether body (outside nested function literals)
// defers a function literal that calls recover() or a function or method in
// `recovering`, so that its function binds its own `$panic` cell.
func (ctx *Ctx) defersRecovering(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			if fl, ok := n.Call.Fun.(*ast.FuncLit); ok {
				found = found || callsRecoverDirectly(ctx.info, fl.Body)
			} else {
				found = found || ctx.recoveringCallee(n.Call.Fun)
			}
		}
		return !found
	})
	return found
}

// recoveringCallee reports whether fun is a function or a method of a concrete
// type in `recovering`.
func (ctx *Ctx) recoveringCallee(fun ast.Expr) bool {
	switch fun := ast.Unparen(fun).(type) {
	case *ast.Ident:
		f, ok := ctx.info.Uses[fun].(*types.Func)
		return ok && ctx.recovering[f.Origin()]
	case *ast.SelectorExpr:
		sel := ctx.info.Selections[fun]
		return sel != nil && sel.Kind() == types.MethodVal && ctx.recovering[sel.Obj().(*types.Func).Origin()]
	}
	return false
}

// deferredRecovering returns the `'deferred` declaration of fun, if fun is a
// function or a method of a concrete type in `recovering`.
func (ctx *Ctx) deferredRecovering(fun ast.Expr) (glang.Expr, bool) {
	if !ctx.recoveringCallee(fun) {
		return nil, false
	}
	switch fun := ast.Unparen(fun).(type) {
	case *ast.Ident:
		return ctx.functionNamed(fun, fun.Name+"'deferred"), true
	case *ast.SelectorExpr:
		return ctx.methodVal(fun, ctx.info.Selections[fun], fun.Sel.Name+"'deferred"), true
	}
	return nil, false
}

// wrapFuncBody wraps the body of a function (with its parameters' allocations)
// with `with_defer:` (if it defers), `with_defer_recover:` (if a deferred
// function literal calls recover()) or `exception_do`, and then returns the
// values of the result variables (`#()` if there are none), which are
// allocated around it: a named result under its name, another one as `$resI`,
// and `$resI` is bound to result I's variable in either case.
func (ctx *Ctx) wrapFuncBody(body glang.Expr, ft *ast.FuncType) glang.Expr {
	res := ctx.curFuncType.Results()
	switch {
	case ctx.usesRecover:
		body = glang.NewCallExpr(glang.VerbatimExpr("with_defer_recover:"), body)
	case ctx.usesDefer:
		body = glang.NewCallExpr(glang.VerbatimExpr("with_defer:"), body)
	default:
		body = glang.NewCallExpr(glang.VerbatimExpr("exception_do"), body)
	}
	var vals glang.TupleExpr
	for i := range res.Len() {
		vals = append(vals, glang.DerefExpr{X: resultCell(i), Ty: ctx.glangType(ft, res.At(i).Type())})
	}
	if len(vals) == 0 {
		vals = glang.TupleExpr{glang.Tt}
	}
	body = glang.LetExpr{ValExpr: body, Cont: vals}
	for i := res.Len() - 1; i >= 0; i-- {
		t := ctx.glangType(ft, res.At(i).Type())
		name := string(resultCell(i))
		if n := res.At(i).Name(); n != "" && n != "_" {
			name = n
			body = glang.LetExpr{Names: []string{string(resultCell(i))}, ValExpr: glang.IdentExpr(n), Cont: body}
		}
		body = glang.LetExpr{
			Names: []string{name},
			ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"), t,
				glang.NewCallExpr(glang.VerbatimExpr("GoZeroVal"), t, glang.Tt)),
			Cont: body,
		}
	}
	return body
}

func (ctx *Ctx) returnStmt(s *ast.ReturnStmt, cont glang.Expr) glang.Expr {
	if len(s.Results) == 0 {
		return glang.ReturnExpr{Value: glang.Tt}
	}

	exprs := make([]glang.Expr, 0, len(s.Results))
	var expectedReturnTypes []types.Type
	if ctx.curFuncType.Results() != nil {
		for i := range ctx.curFuncType.Results().Len() {
			expectedReturnTypes = append(expectedReturnTypes, ctx.curFuncType.Results().At(i).Type())
		}
	}

	var retExpr glang.Expr
	func() {
		var unconvertedReturnValues []exprWithInfo
		if len(s.Results) == 1 && len(expectedReturnTypes) > 1 {
			// special case
			tupleType, ok := ctx.typeOf(s.Results[0]).(*types.Tuple)
			if !ok {
				ctx.nope(s.Results[0], "the only way for the number of values in a returnStmt to mismatch "+
					"the function's signature is passing through a multiple-returning function")
			}
			for i := range tupleType.Len() {
				unconvertedReturnValues = append(unconvertedReturnValues, exprWithInfo{
					e: glang.IdentExpr(fmt.Sprintf("$ret%d", i)),
					t: tupleType.At(i).Type(),
					n: s.Results[0],
				})
			}
			defer func() {
				var names []string
				for i := range tupleType.Len() {
					names = append(names, fmt.Sprintf("$ret%d", i))
				}
				retExpr = glang.LetExpr{Names: names,
					ValExpr: glang.ParenExpr{Inner: ctx.expr(s.Results[0])},
					Cont:    retExpr,
				}
			}()
		} else {
			for _, result := range s.Results {
				unconvertedReturnValues = append(unconvertedReturnValues, exprWithInfo{
					e: ctx.expr(result),
					t: ctx.typeOf(result),
					n: result,
				})
			}
		}

		if len(unconvertedReturnValues) != len(expectedReturnTypes) {
			log.Print(len(unconvertedReturnValues), len(expectedReturnTypes))
			log.Print(ctx.curFuncType.Results())
			ctx.nope(s, "bug")
		}

		for i, e := range unconvertedReturnValues {
			exprs = append(exprs, ctx.handleImplicitConversion(e.n, e.t, expectedReturnTypes[i], e.e))
		}
		// evaluate all the results, then assign them to the result variables
		retExpr = glang.ReturnExpr{Value: glang.Tt}
		for i := len(exprs) - 1; i >= 0; i-- {
			retExpr = glang.NewDoSeq(glang.StoreStmt{Dst: resultCell(i),
				Ty: ctx.glangType(s, expectedReturnTypes[i]), X: glang.IdentExpr(fmt.Sprintf("$r%d", i))}, retExpr)
		}
		for i := len(exprs) - 1; i >= 0; i-- {
			retExpr = glang.LetExpr{Names: []string{fmt.Sprintf("$r%d", i)}, ValExpr: exprs[i], Cont: retExpr}
		}
	}()

	return glang.SeqExpr{Expr: retExpr, Cont: cont}
}

func (ctx *Ctx) deferStmt(s *ast.DeferStmt, cont glang.Expr) (expr glang.Expr) {
	ctx.usesDefer = true
	var fun glang.Expr
	args := ctx.callArgs(s.Call)
	if fl, ok := s.Call.Fun.(*ast.FuncLit); ok {
		if callsRecoverDirectly(ctx.info, fl.Body) {
			ctx.usesRecover = true
		}
		ctx.nextFuncLitDeferred = true
		fun = ctx.expr(s.Call.Fun)
		ctx.nextFuncLitDeferred = false
	} else if f, ok := ctx.deferredRecovering(s.Call.Fun); ok {
		ctx.usesRecover = true
		fun = f
		if len(args) == 0 {
			args = []glang.Expr{glang.Tt}
		}
		args = append([]glang.Expr{glang.IdentExpr("$panic")}, args...)
	} else {
		fun = ctx.expr(s.Call.Fun)
	}
	expr = glang.LetExpr{
		ValExpr: glang.NewCallExpr(glang.IdentExpr("$f"), args...),
		Cont:    glang.NewCallExpr(glang.IdentExpr("$oldf"), glang.Tt),
	}

	expr = glang.FuncLit{Body: expr}

	expr = glang.LetExpr{
		Names:   []string{"$oldf"},
		ValExpr: glang.DerefExpr{X: glang.IdentExpr("$defer"), Ty: glang.VerbatimExpr("deferType")},
		Cont:    expr,
	}

	expr = glang.StoreStmt{
		Dst: glang.IdentExpr("$defer"),
		Ty:  glang.VerbatimExpr("deferType"),
		X:   expr,
	}

	expr = glang.LetExpr{
		Names:   []string{"$f"},
		ValExpr: fun,
		Cont:    expr,
	}

	expr = ctx.callExprPrelude(s.Call, expr)
	expr = glang.NewDoSeq(expr, cont)
	return
}

func (ctx *Ctx) selectStmt(s *ast.SelectStmt, cont glang.Expr) (expr glang.Expr) {
	var clauses []glang.CommClause
	var def glang.Expr // nil initially (None)

	chs := make([]glang.Expr, len(s.Body.List)) // nil for a default: case

	// build up select statement itself
	for i, s := range s.Body.List {
		s := s.(*ast.CommClause)
		if s.Comm == nil {
			// a default: case
			def = ctx.stmtList(s.Body, nil)
		} else if c, ok := s.Comm.(*ast.SendStmt); ok {
			chs[i] = ctx.expr(c.Chan)

			clauses = append(clauses, glang.CommClause{
				Comm: glang.SendCase{
					ElemType: ctx.glangType(s.Comm, chanElem(ctx.typeOf(c.Chan))),
					Chan:     glang.IdentExpr(fmt.Sprintf("$ch%d", i)),
					Value:    glang.IdentExpr(fmt.Sprintf("$v%d", i)),
				},
				Body: ctx.stmtList(s.Body, nil),
			})
		} else { // must be a receive stmt
			var recvChan glang.Expr
			var chanType types.Type
			body := ctx.stmtList(s.Body, nil)

			// want to figure out the first statment to run in the body
			switch comm := s.Comm.(type) {
			case *ast.ExprStmt:
				recvExpr := comm.X.(*ast.UnaryExpr)
				if recvExpr.Op != token.ARROW {
					ctx.nope(comm.X, "expected recv statement")
				}
				recvChan = ctx.expr(recvExpr.X)
				chanType = ctx.typeOf(recvExpr.X)
				// nothing extra to run in the body
			case *ast.AssignStmt:
				// XXX: replace the RHS in the assignment statement with an
				// ident, so we can put this straight in the the body list
				if len(comm.Rhs) != 1 {
					ctx.nope(comm, "expected a single receive operation on RHS")
				}
				var rhs ast.Expr = comm.Rhs[0]
				for {
					if r, ok := rhs.(*ast.ParenExpr); ok {
						rhs = r.X
					} else {
						break
					}
				}
				recvExpr := rhs.(*ast.UnaryExpr)
				if recvExpr.Op != token.ARROW {
					ctx.nope(comm.Rhs[0], "expected recv statement")
				}
				recvChan = ctx.expr(recvExpr.X)
				chanType = ctx.typeOf(recvExpr.X)

				// XXX: create a new AST node and enough typing information for
				// an assignStmt to translate.
				t := ctx.info.Types[recvExpr]
				recvVal := ast.NewIdent("$recvVal")
				ctx.info.Types[recvVal] = t
				comm = &ast.AssignStmt{Lhs: comm.Lhs, TokPos: comm.TokPos, Tok: comm.Tok, Rhs: []ast.Expr{recvVal}}

				if comm.Tok == token.DEFINE {
					body = ctx.defineStmt(comm, body)
				} else if comm.Tok == token.ASSIGN {
					body = ctx.assignStmt(comm, body)
				}
			default:
				ctx.unsupported(s.Comm, "unexpected statement in select clause")
			}

			chs[i] = recvChan

			clauses = append(clauses, glang.CommClause{
				Comm: glang.RecvCase{
					ElemType: ctx.glangType(s.Comm, chanElem(chanType)),
					Chan:     glang.IdentExpr(fmt.Sprintf("$ch%d", i)),
				},
				Body: glang.FuncLit{
					Args: []glang.Binder{{Name: "$recvVal"}},
					Body: body,
				},
			})
		}
	}

	expr = glang.NewCallExpr(glang.VerbatimExpr("SelectStmt"), glang.SelectStmtClauses{
		Default: def,
		Clauses: clauses,
	})

	// Go evaluates each case's channel, then its send value, in source order.
	for i := len(chs) - 1; i >= 0; i-- {
		if chs[i] == nil {
			continue
		}
		s := s.Body.List[i].(*ast.CommClause)
		if c, ok := s.Comm.(*ast.SendStmt); ok {
			expr = glang.LetExpr{
				Names:   []string{fmt.Sprintf("$v%d", i)},
				ValExpr: ctx.exprIntoType(c.Value, chanElem(ctx.typeOf(c.Chan))),
				Cont:    expr,
			}
		}
		expr = glang.LetExpr{
			Names:   []string{fmt.Sprintf("$ch%d", i)},
			ValExpr: chs[i],
			Cont:    expr,
		}
	}

	if breaksOut(s.Body) {
		expr = glang.CatchBreakExpr{Body: expr}
	}
	expr = glang.SeqExpr{Expr: expr, Cont: cont}
	return
}

func (ctx *Ctx) sendStmt(s *ast.SendStmt, cont glang.Expr) (expr glang.Expr) {
	elemType := chanElem(ctx.typeOf(s.Chan))
	expr = glang.NewCallExpr(glang.VerbatimExpr("chan.send"),
		ctx.glangType(s, elemType),
		glang.IdentExpr("$chan"),
		glang.IdentExpr("$v"))
	// XXX: left-to-right evaluation, might not match Go
	expr = glang.LetExpr{Names: []string{"$v"},
		ValExpr: ctx.exprIntoType(s.Value, elemType),
		Cont:    expr}
	expr = glang.LetExpr{Names: []string{"$chan"}, ValExpr: ctx.expr(s.Chan), Cont: expr}
	expr = glang.NewDoSeq(expr, cont)
	return
}

func (ctx *Ctx) typeSwitchStmt(s *ast.TypeSwitchStmt, cont glang.Expr) (e glang.Expr) {
	// s.Assign is either y.(type) or x := y.(type); first extract y (an
	// expression) and x (if present)
	var y ast.Expr
	var x *ast.Ident = nil
	switch stmt := s.Assign.(type) {
	case *ast.ExprStmt:
		y = stmt.X.(*ast.TypeAssertExpr).X
	case *ast.AssignStmt:
		if stmt.Tok != token.DEFINE {
			ctx.nope(stmt, "type switch assign not defining a variable")
		}
		y = stmt.Rhs[0].(*ast.TypeAssertExpr).X
		x = stmt.Lhs[0].(*ast.Ident)
	default:
		ctx.nope(stmt, "type switch with unexpected Assign %T", stmt)
	}

	// Get default handler (if it exists)
	e = glang.DoExpr{Expr: glang.Tt}
	for _, c := range s.Body.List {
		if c := c.(*ast.CaseClause); c.List == nil {
			e = ctx.stmtList(c.Body, nil)
			if x != nil {
				e = glang.LetExpr{
					Names: []string{x.Name},
					ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"),
						ctx.glangType(y, ctx.typeOf(y)),
						glang.IdentExpr("$y")),
					Cont: e,
				}
			}
			break
		}
	}

	for i := len(s.Body.List) - 1; i >= 0; i-- {
		c := s.Body.List[i].(*ast.CaseClause)
		if c.List == nil {
			// default case already handled
			continue
		}

		body := ctx.stmtList(c.Body, nil)
		if x != nil {
			addAllocation := func(ty glang.Expr) {
				// in switch x := y.(type), we create a mutable variable for x in
				// each case's body, since its value is y coerced to the right type
				// for that case
				body = glang.LetExpr{
					Names: []string{x.Name},
					ValExpr: glang.NewCallExpr(glang.VerbatimExpr("GoAlloc"), ty,
						glang.IdentExpr("$x")),
					Cont: body,
				}
			}
			if len(c.List) > 1 {
				addAllocation(ctx.glangType(y, ctx.typeOf(y)))
			} else {
				// The type of x will depend on the case

				if types.Identical(ctx.typeOf(c.List[0]), types.Typ[types.UntypedNil]) {
					addAllocation(ctx.glangType(y, ctx.typeOf(y)))
				} else {
					addAllocation(ctx.glangType(c.List[0], ctx.typeOf(c.List[0])))
				}
			}
		}

		e = glang.IfExpr{Cond: glang.IdentExpr("$ok"), Then: body, Else: e}

		if len(c.List) > 1 {
			// In this case, the x actually has the same type as y (i.e. x is just y).
			e = glang.LetExpr{Names: []string{"$x"}, ValExpr: glang.IdentExpr("$y"), Cont: e}

			// The case is taken if y can be converted to any of the types
			getCond := func(i int) glang.Expr {
				ty := ctx.typeOf(c.List[i])
				if b, ok := ty.(*types.Basic); ok && b.Kind() == types.UntypedNil {
					return glang.BinaryExpr{
						X: glang.IdentExpr("$y"),
						Op: glang.BinOp{
							OpId: glang.OpEquals,
							Type: ctx.glangType(y, ctx.typeOf(y)),
						},
						Y: glang.VerbatimExpr("#interface.nil"),
					}
				} else {
					return glang.NewCallExpr(glang.VerbatimExpr("Snd"),
						glang.NewCallExpr(glang.VerbatimExpr("TypeAssert2"),
							ctx.glangType(c.List[i], ty),
							glang.IdentExpr("$y"),
						),
					)
				}
			}
			cond := getCond(0)
			for i := range c.List[1:] {
				cond = glang.BinaryExpr{Op: glang.BinOp{
					OpId: glang.OpLOr,
					Type: glang.VerbatimExpr("go.bool"),
				},
					X: getCond(i + 1), Y: cond}
			}
			e = glang.LetExpr{Names: []string{"$ok"}, ValExpr: cond, Cont: e}
		} else {
			// In this case, x should have the type equal to the single type listed in this case.
			ty := ctx.typeOf(c.List[0])
			if b, ok := ty.(*types.Basic); ok && b.Kind() == types.UntypedNil {
				e = glang.LetExpr{Names: []string{"$x"}, ValExpr: glang.IdentExpr("$y"), Cont: e}
				e = glang.LetExpr{
					Names: []string{"$ok"},
					ValExpr: glang.BinaryExpr{
						X: glang.IdentExpr("$y"),
						Op: glang.BinOp{
							OpId: glang.OpEquals,
							Type: ctx.glangType(y, ctx.typeOf(y)),
						},
						Y: glang.VerbatimExpr("#interface.nil"),
					},
					Cont: e,
				}
			} else {
				e = glang.LetExpr{
					Names: []string{"$x", "$ok"},
					ValExpr: glang.NewCallExpr(glang.VerbatimExpr("TypeAssert2"),
						ctx.glangType(c.List[0], ty),
						glang.IdentExpr("$y"),
					),
					Cont: e,
				}
			}
		}
	}
	// the guard is evaluated after the init statement, in its scope
	e = glang.LetExpr{
		Names:   []string{"$y"},
		ValExpr: ctx.expr(y),
		Cont:    e,
	}
	if s.Init != nil {
		e = glang.ParenExpr{Inner: ctx.stmt(s.Init, e)}
	}
	if breaksOut(s.Body) {
		e = glang.CatchBreakExpr{Body: e}
	}
	e = glang.SeqExpr{Expr: e, Cont: cont}
	return
}

func (ctx *Ctx) stmt(s ast.Stmt, cont glang.Expr) glang.Expr {
	switch s := s.(type) {
	case *ast.ReturnStmt:
		return ctx.returnStmt(s, cont)
	case *ast.BranchStmt:
		return ctx.branchStmt(s, cont)
	case *ast.IfStmt:
		return ctx.ifStmt(s, cont)
	case *ast.GoStmt:
		return ctx.goStmt(s, cont)
	case *ast.ExprStmt:
		return glang.NewDoSeq(ctx.expr(s.X), cont)
	case *ast.AssignStmt:
		if s.Tok == token.DEFINE {
			return ctx.defineStmt(s, cont)
		} else if s.Tok == token.ASSIGN {
			return ctx.assignStmt(s, cont)
		} else {
			return ctx.assignOpStmt(s, cont)
		}
	case *ast.DeclStmt:
		return ctx.varDeclStmt(s, cont)
	case *ast.IncDecStmt:
		return ctx.incDecStmt(s, cont)
	case *ast.ForStmt:
		// note that this might be a nested loop,
		// in which case the loop var gets replaced by the inner loop.
		return ctx.forStmt(s, nil, cont)
	case *ast.RangeStmt:
		return glang.SeqExpr{Expr: ctx.rangeStmt(s, nil), Cont: cont}
	case *ast.LabeledStmt:
		return ctx.labeledStmt(s, cont)
	case *ast.BlockStmt:
		return ctx.blockStmt(s, cont)
	case *ast.SwitchStmt:
		return ctx.switchStmt(s, cont)
	case *ast.TypeSwitchStmt:
		return ctx.typeSwitchStmt(s, cont)
	case *ast.DeferStmt:
		return ctx.deferStmt(s, cont)
	case *ast.SelectStmt:
		return ctx.selectStmt(s, cont)
	case *ast.SendStmt:
		return ctx.sendStmt(s, cont)
	default:
		ctx.unsupported(s, "statement %T", s)
	}
	panic("unreachable")
}

func funcName(f *types.Func) string {
	return util.FuncName(f)
}

// funcDeclName returns the name of a package-level function.
func (ctx *Ctx) funcDeclName(d *ast.FuncDecl) string {
	if d.Recv != nil || d.Name.Name != "init" {
		return d.Name.Name
	}
	// dedup init() names by numbering them
	return fmt.Sprintf("init.%d", slices.Index(ctx.inits, d))
}

// Returns a glang.FuncDecl and maybe also a glang.NameDecl. If the function is `_`, this
// returns None.
func (ctx *Ctx) funcDecl(d *ast.FuncDecl) {
	ctx.curFuncType = ctx.typeOf(d.Name).(*types.Signature)
	defer func() {
		ctx.curFuncType = nil
	}()

	funcName := funcName(ctx.info.ObjectOf(d.Name).(*types.Func))
	if funcName == "_" {
		return
	}
	ctx.curDecl = funcName
	defer func() { ctx.curDecl = "" }()
	recovering := ctx.recovering[ctx.info.Defs[d.Name].(*types.Func)]

	if d.Recv == nil {
		funcName = ctx.funcDeclName(d)
		// Always emit func name decl, even if the function is trusted or axiomatized.
		funcId := ctx.info.Defs[d.Name].Pkg().Path() + "." + funcName
		ctx.out.funcDecls = append(ctx.out.funcDecls, glang.ConstDecl{
			Name: funcName,
			Val:  glang.StringLiteral{Value: funcId},
			Type: glang.VerbatimExpr("go_string"),
		})
		if recovering {
			ctx.out.funcDecls = append(ctx.out.funcDecls, glang.ConstDecl{
				Name: funcName + "'deferred",
				Val:  glang.StringLiteral{Value: funcId + "'deferred"},
				Type: glang.VerbatimExpr("go_string"),
			})
		}
		ctx.functions = append(ctx.functions, d)
	}

	if ctx.filter.GetAction(funcName) != declfilter.Translate {
		return
	}

	// A type declared in a translated function is translated as a package-level
	// type of the same name, which must therefore be unique in the package. In a
	// generic function it is a distinct type at each instantiation, which one
	// descriptor cannot be.
	sig := ctx.info.Defs[d.Name].Type().(*types.Signature)
	generic := sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0
	for _, g := range util.TypeDecls(d) {
		for _, spec := range g.Specs {
			spec := spec.(*ast.TypeSpec)
			name := spec.Name.Name
			if generic {
				ctx.unsupported(spec, "local type %s in a generic function", name)
			}
			if ctx.localTypes[name] || ctx.info.Defs[spec.Name].Pkg().Scope().Lookup(name) != nil {
				ctx.unsupported(spec, "local type %s: the name is not unique in the package", name)
			}
			ctx.localTypes[name] = true
			ctx.typeDecl(spec)
		}
	}

	ctx.usesDefer = false
	ctx.usesRecover = false
	ctx.recoverCell = ""
	ctx.nextFuncLitDeferred = false
	var deferredName string
	var fd glang.FuncDecl
	addSourceDoc(d.Doc, &fd.Comment)
	ctx.addSourceFile(d, &fd.Comment)

	maybeAddReceiver := func() {}
	if d.Recv != nil {
		if len(d.Recv.List) != 1 {
			ctx.nope(d, "function with multiple receivers")
		}
		receiver := d.Recv.List[0]
		recvType := types.Unalias(ctx.typeOf(receiver.Type))
		// recvType must be either a "named" type or a pointer type that points to a named type.
		if baseType, ok := recvType.(*types.Pointer); ok {
			recvType = baseType.Elem()
		}
		namedType, ok := recvType.(*types.Named)
		if !ok {
			ctx.nope(d.Recv, "expected named type as method receiver, got %T", recvType)
		}
		for i := range namedType.TypeArgs().Len() {
			arg := namedType.TypeArgs().At(i)
			if arg, ok := arg.(*types.TypeParam); ok {
				fd.TypeArgs = append(fd.TypeArgs, glang.TermIdent(typeParamName(arg)))
			} else {
				// it doesn't seem possible to have the receiver be a specialized
				// generic type (all args are interpreted as bound parameters)
				ctx.nope(d, "instantiated type argument in function with non-parameter")
			}
		}
		typeName := namedType.Obj().Name()

		fd.Name = glang.TypeMethod(typeName, d.Name.Name)
		deferredName = glang.TypeMethod(typeName, d.Name.Name+"'deferred")

		name := "_"
		if len(receiver.Names) > 0 {
			name = receiver.Names[0].Name
		}
		fd.RecvArg = &glang.Binder{Name: name}
		if name != "_" && name != "" {
			maybeAddReceiver = func() {
				fd.Body = glang.LetExpr{
					Names: []string{name},
					ValExpr: glang.NewCallExpr(
						glang.VerbatimExpr("GoAlloc"),
						ctx.glangType(receiver, ctx.typeOf(receiver.Type)),
						glang.IdentExpr(name)),
					Cont: fd.Body,
				}
			}
		}
	} else {
		fd.Name = glang.FuncImpl(funcName)
		deferredName = glang.FuncImpl(funcName + "'deferred")
		switch ctx.filter.GetAction(funcName) {
		case declfilter.Trust:
			return
		case declfilter.Axiomatize:
			return
		}
		for _, p := range ctx.typeParamList(d.Type.TypeParams) {
			fd.TypeArgs = append(fd.TypeArgs, glang.TermIdent(p))
		}
	}

	if d.Body == nil {
		ctx.unsupported(d, "external function")
	}

	if recovering {
		ctx.recoverCell = "$recover"
	}
	body := ctx.blockStmt(d.Body, nil)

	fd.Body = body
	var argTypes []glang.Expr
	fd.Args, argTypes = ctx.paramList(d.Type.Params)

	for i, arg := range fd.Args {
		if arg.Name != "_" && arg.Name != "" {
			fd.Body = glang.LetExpr{
				Names: []string{arg.Name},
				ValExpr: glang.NewCallExpr(
					glang.VerbatimExpr("GoAlloc"),
					argTypes[i], glang.IdentExpr(arg.Name)),
				Cont: fd.Body,
			}
		}
	}
	maybeAddReceiver()
	fd.Body = ctx.wrapFuncBody(fd.Body, d.Type)

	if recovering {
		// only F'deferred: the ordinary F (called directly, or deferred as a
		// function value, a method value or an interface method) has no
		// definition, so a program that reaches it is unprovable
		fd.Name = deferredName
		fd.RecoverArg = true
	}
	ctx.out.funcImplDecls = append(ctx.out.funcImplDecls, funcImplDecl{fd})
}

// this should only be used for untyped constant literals
func (ctx *Ctx) constantLiteral(e ast.Expr) glang.Expr {
	// FIXME: emit `Convert` rather than doing it all statically here.
	val := ctx.info.Types[e].Value
	if e, ok := e.(*ast.Ident); ok {
		val = ctx.info.ObjectOf(e).(*types.Const).Val()
	}
	t := ctx.typeOf(e)
	if b, ok := t.Underlying().(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
		// an integer-valued untyped float constant used at an integer type
		if iv := constant.ToInt(val); iv.Kind() == constant.Int {
			val = iv
		}
	}
	v := constant.Val(val)
	constInt := func(cons string) glang.Expr {
		switch v := v.(type) {
		case *big.Int:
			return glang.ToVal{Value: glang.NewCallExpr(glang.VerbatimExpr(cons), glang.ZLiteral{Value: v})}
		case int64:
			return glang.ToVal{Value: glang.NewCallExpr(glang.VerbatimExpr(cons), glang.ZLiteral{Value: big.NewInt(v)})}
		}
		ctx.nope(e, "expected integer constant")
		return nil
	}

	switch t := t.Underlying().(type) {
	case *types.Basic:
		switch t.Kind() {
		case types.Bool, types.UntypedBool:
			return glang.GooseBoolLiteral(v.(bool))
		case types.Uint64, types.Int64, types.Int, types.Uint, types.Uintptr:
			return constInt("W64")
		case types.Uint32, types.Int32:
			return constInt("W32")
		case types.Uint16, types.Int16:
			return constInt("W16")
		case types.Uint8, types.Int8:
			return constInt("W8")
		case types.String, types.UntypedString:
			return glang.ToVal{Value: glang.StringLiteral{Value: v.(string)}}
		case types.UntypedNil:
			return glang.VerbatimExpr("UntypedNil")
		case types.UntypedInt, types.UntypedRune, types.UntypedFloat:
			if _, lit := untypedLiteral(val, t.Kind() == types.UntypedFloat); lit != nil {
				return lit
			}
		case types.Float64:
			f, _ := constant.Float64Val(val)
			if f == 0 {
				// -0 == 0 is true, so this turns -0 into +0: a Go constant is exact
				// and never negative zero, but Float64Val returns -0 for a negative
				// constant that underflows.
				f = 0
			}
			bits := math.Float64bits(f)
			return glang.Int64Val{Value: glang.ZLiteral{Value: new(big.Int).SetUint64(bits)}}
		case types.Float32:
			f, _ := constant.Float32Val(val)
			if f == 0 {
				// -0 == 0 is true, so this turns -0 into +0: a Go constant is exact
				// and never negative zero, but Float32Val returns -0 for a negative
				// constant that underflows.
				f = 0
			}
			bits := math.Float32bits(f)
			return glang.Int32Val{Value: glang.ZLiteral{Value: new(big.Int).SetUint64(uint64(bits))}}
		}
	}
	ctx.unsupported(e, "unsupported constant val")
	return nil
}

// untypedLiteral is the exact value of an integer or float constant, at untyped
// float (#(mkRat n d), lowest terms) if asFloat, else at untyped int (#(n : Int)).
// lit is nil for other constants.
func untypedLiteral(val constant.Value, asFloat bool) (k types.BasicKind, lit glang.Expr) {
	if asFloat {
		num, den := constant.Num(val), constant.Denom(val)
		if num.Kind() == constant.Int && den.Kind() == constant.Int {
			return types.UntypedFloat, glang.ToVal{Value: glang.VerbatimExpr(
				fmt.Sprintf("mkRat (%s : Int) %s", num.ExactString(), den.ExactString()))}
		}
	} else if val.Kind() == constant.Int {
		v, _ := new(big.Int).SetString(val.ExactString(), 10)
		return types.UntypedInt, glang.ToVal{Value: glang.ZLiteral{Value: v}}
	}
	return 0, nil
}

// constSpec handles one specification in a const block
func (ctx *Ctx) constSpec(spec *ast.ValueSpec) {
	// Note that a spec is one line, typically something like `C = 1` or maybe just C
	// if using iota, and spec.Names has more than 1 item only for something like
	// `C, D = 2, 3`.
	for i := range spec.Names {
		if spec.Names[i].Name == "_" {
			continue
		}
		switch ctx.filter.GetAction(spec.Names[i].Name) {
		case declfilter.Axiomatize:
			ctx.out.constDecls = append(ctx.out.constDecls, glang.AxiomDecl{DeclName: spec.Names[i].Name,
				Type: glang.VerbatimExpr("val"),
			})
		case declfilter.Translate:
			func() {
				cd := glang.ConstDecl{
					Name: spec.Names[i].Name,
				}
				// copy the line comment only to the first one
				if i == 0 {
					addSourceDoc(spec.Comment, &cd.Comment)
				}
				cd.Val = ctx.constantLiteral(spec.Names[i])
				cd.Type = glang.VerbatimExpr("val")
				ctx.out.constDecls = append(ctx.out.constDecls, cd)
			}()
		}
	}
}

func (ctx *Ctx) constDecl(d *ast.GenDecl) {
	for _, spec := range d.Specs {
		ctx.constSpec(spec.(*ast.ValueSpec))
	}
}

// functionConstSpec translates constant declarations within functions, which
// become GooseLang let bindings (unlike constSpec, which creates Lean
// definitions); supports untyped ints (unlike varSpec)
func (ctx *Ctx) functionConstSpec(spec *ast.ValueSpec, cont glang.Expr) glang.Expr {
	var e glang.Expr = cont
	// Note that a spec is one line, typically something like `C = 1` or maybe just C
	// if using iota, and spec.Names has more than 1 item only for something like
	// `C, D = 2, 3`.

	// reverse iteration order because each expression uses the previous as a
	// continuation
	for i := len(spec.Names) - 1; i >= 0; i-- {
		if spec.Names[i].Name == "_" {
			continue
		}
		constVal := ctx.constantLiteral(spec.Names[i])
		e = glang.TermLetExpr{
			Name:    spec.Names[i].Name,
			ValExpr: constVal,
			Cont:    e,
		}
	}
	return e
}

func (ctx *Ctx) globalVarDecl(d *ast.GenDecl) {
	for _, spec := range d.Specs {
		s := spec.(*ast.ValueSpec)
		// A type declared in a function literal of a translated initializer is not
		// registered as a package-level type (only a FuncDecl's local types are, in
		// Ctx.funcDecl): its uses would resolve to the package-level type of the
		// same name, or to nothing. Refuse it.
		for _, name := range s.Names {
			if ctx.varAction(name.Name, name.Pos()) != declfilter.Translate {
				continue
			}
			for _, g := range util.TypeDecls(s) {
				for _, ts := range g.Specs {
					ctx.unsupported(ts, "local type %s in a package-level variable's initializer",
						ts.(*ast.TypeSpec).Name.Name)
				}
			}
			break
		}
		for _, name := range s.Names {
			if ctx.varAction(name.Name, name.Pos()) == declfilter.Skip {
				// no name, X.init, allocation or init step (skip.go)
				ctx.recordSkipped(s, name)
				continue
			}
			if name.Name == "_" {
				continue
			}
			ctx.out.varDecls = append(ctx.out.varDecls, glang.ConstDecl{
				Name: name.Name,
				Val: glang.StringLiteral{
					Value: ctx.info.Defs[name].Pkg().Path() + "." + ctx.info.Defs[name].Name(),
				},
				Type: glang.VerbatimExpr("go_string"),
			})
			// A trusted variable's initializer X'init (allocation included) is
			// defined in TrustedCode.
			switch ctx.filter.GetAction(name.Name) {
			case declfilter.Translate:
				ctx.globalVars = append(ctx.globalVars, name)
			case declfilter.Trust:
				// A trusted variable with no initializer (one the linker
				// sets, as runtime.buildVersion) gets an X'init too, run
				// where a translated one is allocated.
				if s.Values == nil {
					ctx.trustedNoInitVars = append(ctx.trustedNoInitVars, name)
				}
			case declfilter.Axiomatize:
				if s.Values != nil {
					ctx.out.varDecls = append(ctx.out.varDecls, glang.AxiomDecl{
						DeclName: name.Name + "'init",
						Type:     glang.VerbatimExpr("val"),
					})
				}
			}
		}
	}
}

func stringLitValue(lit *ast.BasicLit) string {
	if lit.Kind != token.STRING {
		panic("unexpected non-string literal")
	}
	s, err := strconv.Unquote(lit.Value)
	if err != nil {
		panic("unexpected string literal value: " + err.Error())
	}
	return s
}

func importSuffixAlias(pkgPath string, suffixLen int) string {
	parts := strings.Split(glang.GoPathToIdentPath(pkgPath), "/")
	if suffixLen > len(parts) {
		suffixLen = len(parts)
	}
	return glang.ToIdent(strings.Join(parts[len(parts)-suffixLen:], "_"))
}

// uniqueImportAliases assigns aliases (used in the names of the Assumptions
// class fields) for imports whose Go package names collide. It tries
// increasingly long import-path suffixes until every package gets a unique
// identifier that also avoids refs already present in used.
//
// For example, imports ending in "a/v1" and "b/v1" both have package name "v1",
// so the one-component suffix "v1" conflicts and the two-component suffixes
// become "a_v1" and "b_v1". If imports ended in "x/a/v1" and "y/a/v1",
// "a_v1" would still conflict, so the aliases would become "x_a_v1" and
// "y_a_v1".
func uniqueImportAliases(pkgs []*types.Package, used map[string]bool) map[string]string {
	aliases := make(map[string]string)
	if len(pkgs) == 0 {
		return aliases
	}

	maxParts := 0
	for _, pkg := range pkgs {
		if n := len(strings.Split(glang.GoPathToIdentPath(pkg.Path()), "/")); n > maxParts {
			maxParts = n
		}
	}

	for suffixLen := 1; suffixLen <= maxParts; suffixLen++ {
		counts := make(map[string]int)
		candidates := make(map[string]string)
		for _, pkg := range pkgs {
			alias := importSuffixAlias(pkg.Path(), suffixLen)
			candidates[pkg.Path()] = alias
			counts[alias]++
		}

		ok := true
		for _, alias := range candidates {
			if counts[alias] != 1 || used[alias] {
				ok = false
				break
			}
		}
		if ok {
			for path, alias := range candidates {
				aliases[path] = alias
			}
			return aliases
		}
	}

	// If no common suffix length worked, fall back to the full-path alias for
	// each package and append numeric suffixes only when that full-path alias is
	// already taken.
	for _, pkg := range pkgs {
		base := importSuffixAlias(pkg.Path(), maxParts)
		alias := base
		for n := 0; used[alias]; n++ {
			alias = fmt.Sprintf("%s_%d", base, n)
		}
		aliases[pkg.Path()] = alias
		used[alias] = true
	}
	return aliases
}

func (ctx *Ctx) imports(d []ast.Spec) {
	for _, s := range d {
		s := s.(*ast.ImportSpec)
		importPath := stringLitValue(s.Path)
		if !ctx.filter.ShouldImport(importPath) {
			continue
		}

		n := ctx.info.PkgNameOf(s)
		if _, ok := ctx.importNames[n.Imported().Path()]; !ok {
			ctx.importNames[n.Imported().Path()] = n
			ctx.importNamesOrdered = append(ctx.importNamesOrdered, n)
			ctx.out.importDecls = append(ctx.out.importDecls, glang.ImportDecl{Path: importPath})
		}
	}
}

func (ctx *Ctx) finalizeImports() {
	// First group imports by their Go package name. Different import paths can
	// still have the same package name, for example "a/v1" and "b/v1" can both
	// declare package "v1".
	pkgs := ctx.assumptionPkgs()
	importsByName := make(map[string][]*types.Package)
	for _, pkg := range pkgs {
		importsByName[pkg.Name()] = append(importsByName[pkg.Name()], pkg)
	}

	// Imports with unique package names are referred to by their package name.
	usedRefs := make(map[string]bool)
	for _, pkg := range pkgs {
		if len(importsByName[pkg.Name()]) == 1 {
			ref := glang.ToIdent(pkg.Name())
			ctx.importAssumptions[pkg.Path()] = "import_" + ref + "_Assumption"
			usedRefs[ref] = true
		}
	}

	// Imports with colliding package names get path-suffix aliases.
	seenName := make(map[string]bool)
	for _, pkg := range pkgs {
		name := pkg.Name()
		group := importsByName[name]
		if len(group) == 1 || seenName[name] {
			continue
		}
		seenName[name] = true

		aliases := uniqueImportAliases(group, usedRefs)
		for _, groupPkg := range group {
			ref := aliases[groupPkg.Path()]
			ctx.importAssumptions[groupPkg.Path()] = "import_" + ref + "_Assumption"
			usedRefs[ref] = true
		}
	}
}

func (ctx *Ctx) pkgRef(pkg *types.Package) string {
	if pkg == nil {
		return ""
	}
	if _, ok := ctx.importNames[pkg.Path()]; !ok && pkg.Path() != ctx.pkgPath {
		ctx.referencedPkgs[pkg.Path()] = pkg
	}
	// Lean namespaces are global, so packages are referred to by their full
	// (unique) namespace; see glang.LeanNamespace. This is unquoted since it is
	// quoted when printed.
	//
	// References are rooted (`_root_.Perennial.<ns>`): a relative reference
	// `errors.X` from inside namespace `a.errors` would resolve to
	// `a.errors.X`.
	return "_root_.Perennial." + strings.ReplaceAll(glang.GoPathToIdentPath(pkg.Path()), "/", ".")
}

// referencedPkgsOrdered returns the packages the translation refers to without
// importing in Go that pass filter.ShouldImport, in sorted path order.
func (ctx *Ctx) referencedPkgsOrdered() []*types.Package {
	var pkgs []*types.Package
	for _, path := range slices.Sorted(maps.Keys(ctx.referencedPkgs)) {
		if ctx.filter.ShouldImport(path) {
			pkgs = append(pkgs, ctx.referencedPkgs[path])
		}
	}
	return pkgs
}

// assumptionPkgs returns the direct Go imports (in import order) followed by
// the filtered referenced packages (in path order): every package whose
// Assumptions class joins this package's Assumptions class.
func (ctx *Ctx) assumptionPkgs() []*types.Package {
	pkgs := make([]*types.Package, 0, len(ctx.importNamesOrdered)+len(ctx.referencedPkgs))
	for _, impName := range ctx.importNamesOrdered {
		pkgs = append(pkgs, impName.Imported())
	}
	return append(pkgs, ctx.referencedPkgsOrdered()...)
}

// referencedImports adds the imports of the modules of the packages the
// translation refers to without importing them in Go (a method of a type of
// a package it reaches only through another's results), in path order.
func (ctx *Ctx) referencedImports() {
	for _, pkg := range ctx.referencedPkgsOrdered() {
		ctx.out.importDecls = append(ctx.out.importDecls, glang.ImportDecl{Path: pkg.Path()})
	}
}

func (ctx *Ctx) importAssumptionName(pkg *types.Package) string {
	if name, ok := ctx.importAssumptions[pkg.Path()]; ok {
		return name
	}
	return "import_" + glang.ToIdent(pkg.Name()) + "_Assumption"
}

func (ctx *Ctx) decl(d ast.Decl) {
	switch d := d.(type) {
	case *ast.FuncDecl:
		ctx.funcDecl(d)
	case *ast.GenDecl:
		switch d.Tok {
		case token.IMPORT:
			// Imports are pre-scanned in Ctx.files so package-wide aliases are
			// finalized before declaration translation. Ignore them here to keep
			// decl safe to call on every top-level declaration.
			return
		case token.CONST:
			ctx.constDecl(d)
		case token.VAR:
			ctx.globalVarDecl(d)
		case token.TYPE:
			for _, spec := range d.Specs {
				ctx.typeDecl(spec.(*ast.TypeSpec))
			}
		default:
			ctx.nope(d, "unknown token type in decl")
		}
	case *ast.BadDecl:
		ctx.nope(d, "bad declaration in type-checked code")
	default:
		ctx.nope(d, "top-level decl")
	}
}

func (ctx *Ctx) packagePropClass() []glang.Decl {
	var decls = []glang.Decl{}

	// toposort named types specs
	nameToTypeSpecMap := make(map[string]*ast.TypeSpec)
	for _, t := range ctx.namedTypeSpecs {
		nameToTypeSpecMap[t.Name.Name] = t
	}
	for t := range toposort.ToposortSeq(slices.Values(ctx.namedTypeSpecs),
		func(s *ast.TypeSpec) iter.Seq[*ast.TypeSpec] {
			return func(yield func(s *ast.TypeSpec) bool) {
				if ctx.filter.GetAction(s.Name.Name) == declfilter.Axiomatize {
					return
				}
				for n := range util.TypeGetDependencies(ctx.pkgPath, ctx.typeOf(s.Type)) {
					if t, ok := nameToTypeSpecMap[n]; ok {
						if !yield(t) {
							return
						}
					}
				}
			}
		},
		func(cycle []*ast.TypeSpec) {
			s := "cycle: "
			sep := ""
			for _, t := range cycle {
				s += sep + t.Name.Name
				sep = "-> "
			}
			ctx.unsupported(cycle[0], "%s", s)
		}) {
		tdecls := ctx.namedTypeSemanticsDecl(t)
		if ctx.filter.GetAction(t.Name.Name) == declfilter.Translate {
			for _, s := range util.AnonStructsInDef(ctx.typeOf(t.Type)) {
				if a, ok := ctx.anonStructs[util.AnonStructName(s)]; ok {
					decls = append(decls, ctx.anonStructDecls(a)...)
				}
			}
		}
		decls = append(decls, tdecls...)
	}
	for i := 0; i < len(ctx.anonStructOrder); i++ {
		decls = append(decls, ctx.anonStructDecls(ctx.anonStructOrder[i])...)
	}

	ctx.finalizeImports()
	decls = append(decls, packageAssumptionsDecl{glang.VerbatimDecl{Content: ctx.leanPackagePropClass(ctx.namedTypeSpecs)}})

	return decls
}

// After using Ctx to translate every decl, this will return the extra decls
// that should be added to the accumulated set of glang.Decls.
func (ctx *Ctx) finalExtraDecls() {
	var decls = []glang.Decl{}

	decls = append(decls, ctx.skippedDecls()...)
	decls = append(decls, glang.VerbatimDecl{Content: ctx.leanInfoInstance()})

	initFunc := glang.FuncDecl{Name: "initialize'"}

	var e glang.Expr

	// call the init functions
	for i := range ctx.inits {
		init := ctx.funcDeclName(ctx.inits[len(ctx.inits)-i-1])
		e = glang.NewDoSeq(glang.NewCallExpr(
			glang.NewCallExpr(glang.VerbatimExpr("FuncResolve"), ctx.termIdent(init), glang.ListExpr{}, glang.Tt),
			glang.Tt), e)
	}

	// (a package that skips blank variables lists all of them: checkSkipConfig)
	if ctx.filter.GetAction("_") == declfilter.Axiomatize && !ctx.skipsBlank {
		decls = append(decls, glang.AxiomDecl{
			DeclName: "_'init",
			Type:     glang.VerbatimExpr("val"),
		})
	}

	// initialize all global vars
	for i := range ctx.info.InitOrder {
		init := ctx.info.InitOrder[len(ctx.info.InitOrder)-i-1]

		switch ctx.initAction(init) {
		case declfilter.Skip:
			// A skipped initializer has no step; the others keep Go's
			// relative order.
			continue
		case declfilter.Axiomatize, declfilter.Trust:
			// Not translated: the X.init of each of its variables, left to
			// right (a blank variable's is the package's _.init).
			for i := len(init.Lhs) - 1; i >= 0; i-- {
				e = glang.NewDoSeq(
					glang.NewCallExpr(ctx.termIdent(init.Lhs[i].Name()+"'init"), glang.Tt),
					e)
			}
			continue
		}
		ctx.curDecl = "the initializer of " + varNames(init.Lhs)
		if n, msg, bad := modelcheck.PackageVar(ctx.info, init); bad {
			ctx.unsupported(n, "%s", msg)
		}

		// Execute assignments left-to-right
		for i := len(init.Lhs); i > 0; i-- {
			if init.Lhs[i-1].Name() != "_" {
				e = glang.NewDoSeq(
					glang.StoreStmt{
						Dst: glang.NewCallExpr(glang.VerbatimExpr("GlobalVarAddr"),
							ctx.termIdent(init.Lhs[i-1].Name()), glang.Tt,
						),
						X:  glang.IdentExpr(fmt.Sprintf("$r%d", i-1)),
						Ty: ctx.glangType(init.Lhs[i-1], init.Lhs[i-1].Type()),
					}, e)
			}
		}
		if e == nil {
			e = glang.DoExpr{Expr: glang.Tt}
		}

		// Determine RHS types, specially handling multiple returns from a function call.
		var rhsTypes []types.Type
		t := ctx.typeOf(init.Rhs)
		if tuple, ok := t.(*types.Tuple); ok {
			for i := range tuple.Len() {
				rhsTypes = append(rhsTypes, tuple.At(i).Type())
			}
		} else {
			rhsTypes = append(rhsTypes, t)
		}

		// collect the RHS expressions
		var rhsExprs []glang.Expr
		if 1 == len(init.Lhs) {
			rhsExprs = append(rhsExprs, ctx.expr(init.Rhs))
		} else {
			// RHS is a function call returning multiple things. Will introduce
			// extra let bindings to destructure those multiple returns.
			for i := range init.Lhs {
				rhsExprs = append(rhsExprs, glang.IdentExpr(fmt.Sprintf("$ret%d", i)))
			}
		}

		// Let bindings for RHSs including conversions
		for i := len(init.Lhs); i > 0; i-- {
			e = glang.LetExpr{
				Names: []string{fmt.Sprintf("$r%d", i-1)},
				ValExpr: ctx.handleImplicitConversion(init.Lhs[i-1], rhsTypes[i-1],
					init.Lhs[i-1].Type(), rhsExprs[i-1]),
				Cont: e,
			}
		}

		// Extra let bindings in case RHS is a multiple-returning function
		if 1 != len(init.Lhs) {
			var n []string
			for i := range init.Lhs {
				n = append(n, fmt.Sprintf("$ret%d", i))
			}
			e = glang.LetExpr{
				Names:   n,
				ValExpr: ctx.exprSpecial(init.Rhs, true),
				Cont:    e,
			}
		}
	}

	ctx.curDecl = ""

	for _, importName := range ctx.importNamesOrdered {
		pkg := importName.Imported()
		e = glang.NewDoSeq(
			glang.NewCallExpr(
				ctx.termIdent(ctx.pkgRef(pkg)+"."+"initialize'"),
				glang.Tt),
			e)
	}

	if e == nil {
		e = glang.DoExpr{Expr: glang.Tt}
	}

	for i := len(ctx.trustedNoInitVars) - 1; i >= 0; i-- {
		e = glang.NewDoSeq(
			glang.NewCallExpr(ctx.termIdent(ctx.trustedNoInitVars[i].Name+"'init"), glang.Tt),
			e)
	}

	for _, varIdent := range ctx.globalVars {
		e = glang.NewDoSeq(
			glang.NewCallExpr(
				glang.VerbatimExpr("go.GlobalAlloc"),
				glang.TermIdent(varIdent.Name),
				ctx.glangType(varIdent, ctx.typeOf(varIdent)),
				glang.Tt,
			),
			e)
	}

	e = glang.NewCallExpr(glang.VerbatimExpr("exception_do"), e)
	e = glang.NewCallExpr(glang.VerbatimExpr("package.init"),
		glang.VerbatimExpr(ctx.pkgIdent),
		glang.FuncLit{Args: nil, Body: e},
	)

	initFunc.Body = e
	decls = append(decls, initFunc)

	decls = append(decls, ctx.packagePropClass()...)
	ctx.out.finalDecls = decls
	for _, a := range ctx.anonStructOrder {
		ctx.out.anonStructDecls = append(ctx.out.anonStructDecls, ctx.anonStructTypeDecls(a)...)
	}
}
