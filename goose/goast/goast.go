// Package goast exports a type-checked Go package as a Lean term of type
// Perennial.Goose.Go.Package (Perennial/Goose/GoAst.lean), the input of Lean
// goose (Perennial/Goose/Translate.lean).
//
// The export makes no translation decisions: it copies the syntax of go/ast
// and what go/types records about it (each expression's type, mode and
// constant value, each identifier's object), unaliasing types. A node it does
// not export yet is written as `unsupported "<what>"`, which Lean goose
// rejects; so the export of any package succeeds, and Lean goose translates
// what it can.
package goast

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"

	"github.com/mit-pdos/perennial/goose/declfilter"
	"github.com/mit-pdos/perennial/goose/glang"
)

type exporter struct {
	pkg  *packages.Package
	info *types.Info
	// the named types mentioned so far (by their origin), and the order in
	// which they were first mentioned
	named      map[*types.TypeName]bool
	namedOrder []*types.Named
	// the package's goose config, or nil to export every declaration
	filter declfilter.DeclFilter
}

func q(s string) string { return glang.LeanRawString(s) }

func list(xs []string) string {
	if len(xs) == 0 {
		return "[]"
	}
	return "[" + strings.Join(xs, ", ") + "]"
}

func (x *exporter) note(t *types.Named) {
	o := t.Origin()
	if !x.named[o.Obj()] {
		x.named[o.Obj()] = true
		x.namedOrder = append(x.namedOrder, o)
	}
}

func pkgPath(p *types.Package) string {
	if p == nil {
		return ""
	}
	return p.Path()
}

var basicKinds = map[types.BasicKind]string{
	types.Bool: "bool", types.Int: "int", types.Int8: "int8", types.Int16: "int16",
	types.Int32: "int32", types.Int64: "int64", types.Uint: "uint", types.Uint8: "uint8",
	types.Uint16: "uint16", types.Uint32: "uint32", types.Uint64: "uint64",
	types.Uintptr: "uintptr", types.Float32: "float32", types.Float64: "float64",
	types.Complex64: "complex64", types.Complex128: "complex128", types.String: "string",
	types.UnsafePointer: "unsafePointer", types.UntypedBool: "untypedBool",
	types.UntypedInt: "untypedInt", types.UntypedRune: "untypedRune",
	types.UntypedFloat: "untypedFloat", types.UntypedComplex: "untypedComplex",
	types.UntypedString: "untypedString", types.UntypedNil: "untypedNil",
}

func (x *exporter) typ(t types.Type) string {
	if t == nil {
		return `(.unsupported "no type")`
	}
	switch t := types.Unalias(t).(type) {
	case *types.Basic:
		if k, ok := basicKinds[t.Kind()]; ok {
			return "(.basic ." + k + ")"
		}
		return `(.unsupported "invalid type")`
	case *types.Named:
		x.note(t)
		var args []string
		for i := range t.TypeArgs().Len() {
			args = append(args, x.typ(t.TypeArgs().At(i)))
		}
		return fmt.Sprintf("(.named %s %s %s)", q(pkgPath(t.Obj().Pkg())), q(t.Obj().Name()), list(args))
	case *types.TypeParam:
		return fmt.Sprintf("(.typeParam %s %d)", q(t.Obj().Name()), t.Index())
	case *types.Pointer:
		return "(.pointer " + x.typ(t.Elem()) + ")"
	case *types.Slice:
		return "(.slice " + x.typ(t.Elem()) + ")"
	case *types.Array:
		return fmt.Sprintf("(.array %d %s)", t.Len(), x.typ(t.Elem()))
	case *types.Map:
		return "(.map " + x.typ(t.Key()) + " " + x.typ(t.Elem()) + ")"
	case *types.Chan:
		dir := map[types.ChanDir]string{types.SendRecv: ".sendRecv", types.SendOnly: ".sendOnly",
			types.RecvOnly: ".recvOnly"}[t.Dir()]
		return "(.chan " + dir + " " + x.typ(t.Elem()) + ")"
	case *types.Struct:
		var fs []string
		for i := range t.NumFields() {
			f := t.Field(i)
			fs = append(fs, fmt.Sprintf("(.mk %s %s %v %s)", q(f.Name()), x.typ(f.Type()),
				f.Embedded(), q(t.Tag(i))))
		}
		return "(.struct " + list(fs) + ")"
	case *types.Signature:
		return x.sig(t)
	case *types.Interface:
		var ms, es []string
		for i := range t.NumExplicitMethods() {
			m := t.ExplicitMethod(i)
			pkg := ""
			if !m.Exported() {
				pkg = pkgPath(m.Pkg())
			}
			ms = append(ms, fmt.Sprintf("(.mk %s %s %s)", q(m.Name()), q(pkg), x.typ(m.Type())))
		}
		for i := range t.NumEmbeddeds() {
			e := t.EmbeddedType(i)
			if _, ok := e.(*types.Union); ok {
				return `(.unsupported "an interface with a union")`
			}
			es = append(es, x.typ(e))
		}
		return "(.interface " + list(ms) + " " + list(es) + ")"
	case *types.Tuple:
		return "(.tuple " + list(x.tupleTypes(t)) + ")"
	}
	return fmt.Sprintf("(.unsupported %s)", q(fmt.Sprintf("type %T", t)))
}

func (x *exporter) tupleTypes(t *types.Tuple) []string {
	var ts []string
	for i := range t.Len() {
		ts = append(ts, x.typ(t.At(i).Type()))
	}
	return ts
}

func (x *exporter) sig(t *types.Signature) string {
	return fmt.Sprintf("(.func %s %v %s)", list(x.tupleTypes(t.Params())), t.Variadic(),
		list(x.tupleTypes(t.Results())))
}

func constVal(v constant.Value) string {
	switch v.Kind() {
	case constant.Bool:
		return fmt.Sprintf("(.bool %v)", constant.BoolVal(v))
	case constant.String:
		s := constant.StringVal(v)
		var bs []string
		for i := 0; i < len(s); i++ {
			bs = append(bs, fmt.Sprint(s[i]))
		}
		return "(.string " + list(bs) + ")"
	case constant.Int:
		return "(.int (" + v.ExactString() + "))"
	case constant.Float:
		num, den := constant.Num(v), constant.Denom(v)
		if num.Kind() == constant.Int && den.Kind() == constant.Int {
			return "(.float (" + num.ExactString() + ") " + den.ExactString() + ")"
		}
	}
	return fmt.Sprintf("(.unsupported %s)", q(v.ExactString()))
}

// mode is the mode of an expression whose recorded type and value is tv.
func mode(tv types.TypeAndValue) string {
	switch {
	case tv.IsVoid():
		return ".novalue"
	case tv.IsBuiltin():
		return ".builtin"
	case tv.IsType():
		return ".typexpr"
	case tv.Value != nil:
		return ".constant"
	case tv.Addressable():
		return ".variable"
	case tv.Assignable():
		return ".mapindex"
	case tv.HasOk():
		return ".commaok"
	}
	return ".value"
}

func (x *exporter) infoOf(e ast.Expr) string {
	tv, ok := x.info.Types[e]
	if !ok {
		// an identifier that declares an object, which go/types does not record in Types
		return fmt.Sprintf("{ ty := %s, mode := .novalue }", x.typ(x.info.TypeOf(e)))
	}
	val := ""
	if tv.Value != nil {
		val = ", val := some " + constVal(tv.Value)
	}
	return fmt.Sprintf("{ ty := %s, mode := %s%s }", x.typ(tv.Type), mode(tv), val)
}

func (x *exporter) obj(id *ast.Ident) string {
	switch o := x.info.ObjectOf(id).(type) {
	case nil:
		return ".none"
	case *types.Var:
		if o.Pkg() != nil && o.Parent() == o.Pkg().Scope() {
			return "(.pkgVar " + q(o.Pkg().Path()) + ")"
		}
		_, def := x.info.Defs[id]
		return fmt.Sprintf("(.localVar %v)", def)
	case *types.Func:
		var targs []string
		if inst, ok := x.info.Instances[id]; ok {
			for i := range inst.TypeArgs.Len() {
				targs = append(targs, x.typ(inst.TypeArgs.At(i)))
			}
		}
		return fmt.Sprintf("(.func %s %s)", q(pkgPath(o.Pkg())), list(targs))
	case *types.Const:
		return fmt.Sprintf("(.const %s %s %s)", q(pkgPath(o.Pkg())), x.typ(o.Type()), constVal(o.Val()))
	case *types.TypeName:
		return ".typeName"
	case *types.Builtin:
		return "(.builtin " + q(o.Name()) + ")"
	case *types.Nil:
		return ".nil"
	case *types.PkgName:
		return "(.pkgName " + q(o.Imported().Path()) + ")"
	}
	return ".none"
}

var binOps = map[token.Token]string{
	token.ADD: "add", token.SUB: "sub", token.MUL: "mul", token.QUO: "quo", token.REM: "rem",
	token.AND: "and", token.OR: "or", token.XOR: "xor", token.SHL: "shl", token.SHR: "shr",
	token.AND_NOT: "andNot", token.LAND: "land", token.LOR: "lor", token.EQL: "eql",
	token.NEQ: "neq", token.LSS: "lss", token.GTR: "gtr", token.LEQ: "leq", token.GEQ: "geq",
}

var assignOps = map[token.Token]token.Token{
	token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL,
	token.QUO_ASSIGN: token.QUO, token.REM_ASSIGN: token.REM, token.AND_ASSIGN: token.AND,
	token.OR_ASSIGN: token.OR, token.XOR_ASSIGN: token.XOR, token.SHL_ASSIGN: token.SHL,
	token.SHR_ASSIGN: token.SHR, token.AND_NOT_ASSIGN: token.AND_NOT,
}

var unOps = map[token.Token]string{
	token.SUB: "neg", token.ADD: "pos", token.NOT: "not", token.XOR: "xor",
	token.ARROW: "arrow", token.AND: "addr",
}

func (x *exporter) unsupportedExpr(e ast.Expr, what string) string {
	return fmt.Sprintf("(.unsupported %s %s)", q(what), x.infoOf(e))
}

func (x *exporter) expr(e ast.Expr) string {
	if tv, ok := x.info.Types[e]; ok && tv.IsType() {
		return "(.typeExpr " + x.infoOf(e) + ")"
	}
	switch e := e.(type) {
	case *ast.Ident:
		return fmt.Sprintf("(.ident %s %s %s)", q(e.Name), x.obj(e), x.infoOf(e))
	case *ast.BasicLit:
		return "(.basicLit " + x.infoOf(e) + ")"
	case *ast.ParenExpr:
		return "(.paren " + x.expr(e.X) + " " + x.infoOf(e) + ")"
	case *ast.UnaryExpr:
		op, ok := unOps[e.Op]
		if !ok {
			return x.unsupportedExpr(e, "unary "+e.Op.String())
		}
		return "(.unary ." + op + " " + x.expr(e.X) + " " + x.infoOf(e) + ")"
	case *ast.BinaryExpr:
		return "(.binary ." + binOps[e.Op] + " " + x.expr(e.X) + " " + x.expr(e.Y) + " " +
			x.infoOf(e) + ")"
	case *ast.CallExpr:
		var args []string
		for _, a := range e.Args {
			args = append(args, x.expr(a))
		}
		return fmt.Sprintf("(.call %s %s %v %s)", x.expr(e.Fun), list(args), e.Ellipsis.IsValid(),
			x.infoOf(e))
	case *ast.StarExpr:
		return "(.star " + x.expr(e.X) + " " + x.infoOf(e) + ")"
	case *ast.SelectorExpr:
		if x.info.Selections[e] == nil {
			// a qualified identifier pkg.Name
			return fmt.Sprintf("(.selector %s %s %s %s)", x.expr(e.X), q(e.Sel.Name), x.obj(e.Sel),
				x.infoOf(e))
		}
		return x.unsupportedExpr(e, "a field or method selector")
	}
	return x.unsupportedExpr(e, fmt.Sprintf("expression %T", e))
}

func (x *exporter) exprs(es []ast.Expr) string {
	var ss []string
	for _, e := range es {
		ss = append(ss, x.expr(e))
	}
	return list(ss)
}

func unsupportedStmt(what string) string {
	return "(.unsupported " + q(what) + ")"
}

func (x *exporter) optStmt(s ast.Stmt) string {
	if s == nil {
		return "none"
	}
	return "(some " + x.stmt(s) + ")"
}

func (x *exporter) stmts(ss []ast.Stmt) string {
	var out []string
	for _, s := range ss {
		out = append(out, x.stmt(s))
	}
	if len(out) == 0 {
		return "[]"
	}
	return "[\n" + strings.Join(out, ",\n") + "]"
}

func (x *exporter) stmt(s ast.Stmt) string {
	switch s := s.(type) {
	case *ast.ExprStmt:
		return "(.expr " + x.expr(s.X) + ")"
	case *ast.AssignStmt:
		switch s.Tok {
		case token.DEFINE:
			return "(.define " + x.exprs(s.Lhs) + " " + x.exprs(s.Rhs) + ")"
		case token.ASSIGN:
			return "(.assign " + x.exprs(s.Lhs) + " " + x.exprs(s.Rhs) + ")"
		}
		return "(.assignOp ." + binOps[assignOps[s.Tok]] + " " + x.expr(s.Lhs[0]) + " " +
			x.expr(s.Rhs[0]) + ")"
	case *ast.IncDecStmt:
		return fmt.Sprintf("(.incDec %s %v)", x.expr(s.X), s.Tok == token.INC)
	case *ast.ReturnStmt:
		return "(.ret " + x.exprs(s.Results) + ")"
	case *ast.IfStmt:
		return "(.ifS " + x.optStmt(s.Init) + " " + x.expr(s.Cond) + " " + x.stmts(s.Body.List) +
			" " + x.optStmt(s.Else) + ")"
	case *ast.ForStmt:
		cond := "none"
		if s.Cond != nil {
			cond = "(some " + x.expr(s.Cond) + ")"
		}
		return "(.forS " + x.optStmt(s.Init) + " " + cond + " " + x.optStmt(s.Post) + " " +
			x.stmts(s.Body.List) + ")"
	case *ast.BlockStmt:
		return "(.block " + x.stmts(s.List) + ")"
	case *ast.DeclStmt:
		d, ok := s.Decl.(*ast.GenDecl)
		if !ok || d.Tok != token.VAR {
			return unsupportedStmt("a declaration other than var")
		}
		var specs []string
		for _, spec := range d.Specs {
			vs := spec.(*ast.ValueSpec)
			var names []ast.Expr
			for _, n := range vs.Names {
				names = append(names, n)
			}
			specs = append(specs, "(.varSpec "+x.exprs(names)+" "+x.exprs(vs.Values)+")")
		}
		return "(.varDecl " + list(specs) + ")"
	case *ast.BranchStmt:
		if s.Label == nil {
			switch s.Tok {
			case token.BREAK:
				return ".brk"
			case token.CONTINUE:
				return ".cont"
			}
		}
		return unsupportedStmt("branch statement " + s.Tok.String())
	}
	return unsupportedStmt(fmt.Sprintf("statement %T", s))
}

func (x *exporter) params(t *types.Tuple) string {
	var ps []string
	for i := range t.Len() {
		name := t.At(i).Name()
		if name == "" {
			name = "_"
		}
		ps = append(ps, fmt.Sprintf("{ name := %s, ty := %s }", q(name), x.typ(t.At(i).Type())))
	}
	return list(ps)
}

func (x *exporter) pos(n ast.Node) string {
	p := x.pkg.Fset.Position(n.Pos())
	return q(fmt.Sprintf("%s:%d:%d", fileBase(p.Filename), p.Line, p.Column))
}

func fileBase(f string) string {
	if i := strings.LastIndex(f, "/"); i >= 0 {
		return f[i+1:]
	}
	return f
}

// funcDecl exports d, and returns the Lean name of its definition
func (x *exporter) funcDecl(d *ast.FuncDecl) string {
	if d.Recv != nil {
		return fmt.Sprintf("(.unsupported %s %s)", q("method "+d.Name.Name), x.pos(d))
	}
	if d.Name.Name == "init" || d.Name.Name == "_" {
		return fmt.Sprintf("(.unsupported %s %s)", q("function "+d.Name.Name), x.pos(d))
	}
	if x.filter != nil && x.filter.GetAction(d.Name.Name) != declfilter.Translate {
		// the Go translator does not translate it either (trusted, axiomatized or
		// skipped by the package's goose config): only its name is exported
		return fmt.Sprintf("(.unsupported %s %s)", q("not translated (goose config): "+d.Name.Name), x.pos(d))
	}
	sig := x.info.Defs[d.Name].Type().(*types.Signature)
	var tps []string
	for i := range sig.TypeParams().Len() {
		tps = append(tps, q(sig.TypeParams().At(i).Obj().Name()))
	}
	body := "none"
	if d.Body != nil {
		body = "(some " + x.stmts(d.Body.List) + ")"
	}
	return fmt.Sprintf(`(.func {
  name := %s
  typeParams := %s
  params := %s
  variadic := %v
  results := %s
  body := %s
  pos := %s })`, q(d.Name.Name), list(tps), x.params(sig.Params()), sig.Variadic(),
		x.params(sig.Results()), body, x.pos(d))
}

func (x *exporter) typeDecls() []string {
	var out []string
	for i := 0; i < len(x.namedOrder); i++ { // x.namedOrder grows as underlying types mention more
		t := x.namedOrder[i]
		var tps []string
		for j := range t.TypeParams().Len() {
			tps = append(tps, q(t.TypeParams().At(j).Obj().Name()))
		}
		out = append(out, fmt.Sprintf("{ pkg := %s, name := %s, typeParams := %s, underlying := %s }",
			q(pkgPath(t.Obj().Pkg())), q(t.Obj().Name()), list(tps), x.typ(t.Underlying())))
	}
	return out
}

// LeanNamespace is the namespace of the export of the package path, under
// Perennial.GoSource.
func LeanNamespace(path string) string {
	return glang.LeanNamespace(path)
}

// Export writes the Lean module of the export of pkg. With a filter (the package's
// goose config, as the Go translator applies it), a function the filter does not
// translate is exported by name only.
func Export(pkg *packages.Package, filter declfilter.DeclFilter) string {
	x := &exporter{pkg: pkg, info: pkg.TypesInfo, named: map[*types.TypeName]bool{}, filter: filter}
	var b strings.Builder
	fmt.Fprintf(&b, "-- autogenerated by goose-ast from %s\nmodule\n\npublic import Perennial.Goose.GoAst\n\n", pkg.PkgPath)
	b.WriteString("@[expose] public section\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
	fmt.Fprintf(&b, "namespace Perennial.GoSource.%s\n\nopen Perennial.Goose.Go\n\n", LeanNamespace(pkg.PkgPath))
	var declNames []string
	for _, f := range pkg.Syntax {
		for _, d := range f.Decls {
			var s string
			switch d := d.(type) {
			case *ast.FuncDecl:
				s = x.funcDecl(d)
			case *ast.GenDecl:
				if d.Tok == token.IMPORT {
					continue
				}
				s = fmt.Sprintf("(.unsupported %s %s)", q(d.Tok.String()+" declaration"), x.pos(d))
			}
			name := fmt.Sprintf("decl%d", len(declNames))
			declNames = append(declNames, name)
			fmt.Fprintf(&b, "def %s : Decl :=\n  %s\n\n", name, s)
		}
	}
	// the imports in the order of their first import spec, file by file (as goose orders them)
	var imports []string
	seen := map[string]bool{}
	for _, f := range pkg.Syntax {
		for _, s := range f.Imports {
			n := x.info.PkgNameOf(s)
			if n == nil || seen[n.Imported().Path()] {
				continue
			}
			seen[n.Imported().Path()] = true
			imports = append(imports, fmt.Sprintf("{ path := %s, name := %s }",
				q(n.Imported().Path()), q(n.Imported().Name())))
		}
	}
	// error, the one predeclared named type with an underlying type
	x.note(types.Universe.Lookup("error").Type().(*types.Named))
	fmt.Fprintf(&b, "def typeDecls : List TypeDecl := [\n  %s]\n\n", strings.Join(x.typeDecls(), ",\n  "))
	fmt.Fprintf(&b, "def pkg : Package where\n  path := %s\n  name := %s\n  imports := %s\n  decls := %s\n  typeDecls := typeDecls\n\n",
		q(pkg.PkgPath), q(pkg.Name), list(imports), list(declNames))
	fmt.Fprintf(&b, "end Perennial.GoSource.%s\n", LeanNamespace(pkg.PkgPath))
	return b.String()
}
