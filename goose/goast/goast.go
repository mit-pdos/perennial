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
	"go/printer"
	"go/token"
	"go/types"
	"go/version"
	"math"
	"sort"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"

	"github.com/mit-pdos/perennial/goose/declfilter"
	"github.com/mit-pdos/perennial/goose/glang"
	"github.com/mit-pdos/perennial/goose/util"
)

type exporter struct {
	pkg  *packages.Package
	info *types.Info
	// the named types mentioned so far (by their origin), and the order in
	// which they were first mentioned
	named      map[*types.TypeName]bool
	namedOrder []*types.Named
	// the package's goose config (the decisions it makes are Lean goose's:
	// Perennial/Goose/Filter.lean), or nil to translate every declaration
	filter declfilter.DeclFilter
	config *declfilter.FilterConfig
	// goose's Go models (util.Models): which types' layouts they change
	models *util.Models
	// the package's type declarations' objects (util.TypeDecls), for layoutModelled
	specObjs []*types.TypeName
	// the identities of the local variables
	varIds map[*types.Var]int
	// the number of init functions exported so far: the Go translator names the
	// i-th (in source order) init.<i>
	inits int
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
	// an alias as written (goose writes it by name), with the type it denotes; byte and rune
	// are basic types named so
	switch a := t.(type) {
	case *types.Alias:
		var args []string
		for i := range a.TypeArgs().Len() {
			args = append(args, x.typ(a.TypeArgs().At(i)))
		}
		return fmt.Sprintf("(.alias %s %s %s %s)", q(pkgPath(a.Obj().Pkg())), q(a.Obj().Name()), list(args),
			x.typ(types.Unalias(a)))
	case *types.Basic:
		if a.Name() == "byte" || a.Name() == "rune" {
			return fmt.Sprintf("(.alias \"\" %s [] (.basic .%s))", q(a.Name()), basicKinds[a.Kind()])
		}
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
		// how Go prints it, packages by path: the key of the name goose gives an unnamed
		// struct type (util.AnonStructName)
		return "(.struct " + list(fs) + " " + q(types.TypeString(t, func(p *types.Package) string { return p.Path() })) + ")"
	case *types.Signature:
		return x.sig(t)
	case *types.Interface:
		// all the methods, by id (types.Interface.Method), and the embedded
		// elements that are not interfaces of methods only
		var ms, es []string
		for i := range t.NumMethods() {
			m := t.Method(i)
			pkg := ""
			if !m.Exported() {
				pkg = pkgPath(m.Pkg())
			}
			ms = append(ms, fmt.Sprintf("(.mk %s %s %s)", q(m.Name()), q(pkg), x.typ(m.Type())))
		}
		for i := range t.NumEmbeddeds() {
			e := t.EmbeddedType(i)
			if ei, ok := e.Underlying().(*types.Interface); ok && ei.IsMethodSet() {
				continue
			}
			es = append(es, x.typ(e))
		}
		// as declared: the explicit methods' signatures and every embedded type (what goose's
		// typeNameable, util.AnonStructParams and translate_types look at)
		var xs, all []string
		for i := range t.NumExplicitMethods() {
			xs = append(xs, x.typ(t.ExplicitMethod(i).Type()))
		}
		for i := range t.NumEmbeddeds() {
			all = append(all, x.typ(t.EmbeddedType(i)))
		}
		return "(.interface " + list(ms) + " " + list(es) + " " + list(xs) + " " + list(all) + ")"
	case *types.Union:
		var ts []string
		for i := range t.Len() {
			ts = append(ts, fmt.Sprintf("(.mk %v %s)", t.Term(i).Tilde(), x.typ(t.Term(i).Type())))
		}
		return "(.union " + list(ts) + ")"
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
	s := x.infoOf1(e)
	var id *ast.Ident
	switch e := e.(type) {
	case *ast.Ident:
		id = e
	case *ast.SelectorExpr:
		if x.info.Selections[e] == nil {
			id = e.Sel
		}
	}
	if id != nil {
		if v, ok := x.info.Uses[id].(*types.Var); ok && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
			p := x.pkg.Fset.Position(e.Pos())
			s = strings.TrimSuffix(s, " }") + fmt.Sprintf(", pos := %s }", q(fmt.Sprintf("%s:%d", fileBase(p.Filename), p.Line)))
		}
	}
	return s
}

func (x *exporter) infoOf1(e ast.Expr) string {
	tv, ok := x.info.Types[e]
	if !ok {
		// an identifier that declares an object, which go/types does not record in Types
		if id, isId := e.(*ast.Ident); isId {
			if c, isConst := x.info.Defs[id].(*types.Const); isConst {
				tv = types.TypeAndValue{Type: c.Type(), Value: c.Val()}
				return x.tvInfo(tv, ".constant")
			}
		}
		return fmt.Sprintf("{ ty := %s, mode := .novalue }", x.typ(x.info.TypeOf(e)))
	}
	return x.tvInfo(tv, mode(tv))
}

func (x *exporter) tvInfo(tv types.TypeAndValue, mode string) string {
	val := ""
	if tv.Value != nil {
		val = ", val := some " + constVal(tv.Value)
		if b, ok := tv.Type.Underlying().(*types.Basic); ok && b.Info()&types.IsFloat != 0 &&
			(tv.Value.Kind() == constant.Int || tv.Value.Kind() == constant.Float) {
			// the constant at float64 and at float32 (go/constant's rounding), as bits;
			// a constant is never -0
			f64, _ := constant.Float64Val(tv.Value)
			f32, _ := constant.Float32Val(tv.Value)
			if f64 == 0 {
				f64 = 0
			}
			if f32 == 0 {
				f32 = 0
			}
			val += fmt.Sprintf(", bits := some (%d, %d)", math.Float64bits(f64), math.Float32bits(f32))
		}
	}
	return fmt.Sprintf("{ ty := %s, mode := %s%s }", x.typ(tv.Type), mode, val)
}

func (x *exporter) obj(id *ast.Ident) string {
	switch o := x.info.ObjectOf(id).(type) {
	case nil:
		return ".none"
	case *types.Var:
		if o.Kind() == types.FieldVar {
			return ".field"
		}
		if o.Pkg() != nil && o.Parent() == o.Pkg().Scope() {
			return "(.pkgVar " + q(o.Pkg().Path()) + ")"
		}
		_, def := x.info.Defs[id]
		vid, ok := x.varIds[o]
		if !ok {
			vid = len(x.varIds)
			x.varIds[o] = vid
		}
		return fmt.Sprintf("(.localVar %v %d)", def, vid)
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
		return fmt.Sprintf("(.binary .%s %s %s %s %s)", binOps[e.Op], x.expr(e.X), x.expr(e.Y),
			x.assignable(e.X, e.Y), x.infoOf(e))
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
		sel := x.info.Selections[e]
		if sel == nil {
			// a qualified identifier pkg.Name
			return fmt.Sprintf("(.selector %s %s %s %s)", x.expr(e.X), q(e.Sel.Name), x.obj(e.Sel),
				x.infoOf(e))
		}
		return fmt.Sprintf("(.fieldSel %s %s %s %s)", x.expr(e.X), q(e.Sel.Name), x.selection(e, sel),
			x.infoOf(e))
	case *ast.CompositeLit:
		var elts []string
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				elts = append(elts, "(.kv "+x.expr(kv.Key)+" "+x.expr(kv.Value)+")")
			} else {
				elts = append(elts, "(.val "+x.expr(el)+")")
			}
		}
		return fmt.Sprintf("(.compositeLit %v %s %s)", e.Type != nil, list(elts), x.infoOf(e))
	case *ast.IndexExpr:
		return "(.index " + x.expr(e.X) + " " + x.expr(e.Index) + " " + x.infoOf(e) + ")"
	case *ast.IndexListExpr:
		return "(.indexList " + x.expr(e.X) + " " + x.infoOf(e) + ")"
	case *ast.SliceExpr:
		return "(.slice " + x.expr(e.X) + " " + x.optExpr(e.Low) + " " + x.optExpr(e.High) + " " +
			x.optExpr(e.Max) + " " + x.infoOf(e) + ")"
	case *ast.TypeAssertExpr:
		if e.Type == nil {
			return x.unsupportedExpr(e, "x.(type) outside a type switch")
		}
		return "(.typeAssert " + x.expr(e.X) + " " + x.typ(x.info.TypeOf(e.Type)) + " " + x.infoOf(e) + ")"
	case *ast.FuncLit:
		sig := x.info.TypeOf(e).(*types.Signature)
		return "(.funcLit " + x.fieldParams(e.Type.Params, sig.Params()) + " " +
			x.params(sig.Results()) + " " + x.stmts(e.Body.List) + " " + x.infoOf(e) + ")"
	}
	return x.unsupportedExpr(e, fmt.Sprintf("expression %T", e))
}

func (x *exporter) optExpr(e ast.Expr) string {
	if e == nil {
		return "none"
	}
	return "(some " + x.expr(e) + ")"
}

// selection exports what go/types records about the selector e.
func (x *exporter) selection(e *ast.SelectorExpr, sel *types.Selection) string {
	kind := map[types.SelectionKind]string{types.FieldVal: ".fieldVal", types.MethodVal: ".methodVal",
		types.MethodExpr: ".methodExpr"}[sel.Kind()]
	var index []string
	for _, i := range sel.Index() {
		index = append(index, fmt.Sprint(i))
	}
	ptrRecv, addrHas, localRecv := false, false, ""
	if f, ok := sel.Obj().(*types.Func); ok {
		recv := f.Type().(*types.Signature).Recv()
		if recv != nil {
			_, ptrRecv = recv.Type().(*types.Pointer)
		}
		if sel.Kind() == types.MethodVal && x.info.Types[e.X].Addressable() {
			ptrType := types.NewPointer(types.Unalias(x.info.TypeOf(e.X)))
			obj, _, _ := types.LookupFieldOrMethod(ptrType, false, f.Pkg(), f.Name())
			addrHas = obj != nil
		}
		o := f.Origin()
		if o.Pkg() != nil && o.Pkg().Path() == x.pkg.PkgPath {
			if r := o.Type().(*types.Signature).Recv(); r != nil {
				t := types.Unalias(r.Type())
				if p, ok := t.(*types.Pointer); ok {
					t = types.Unalias(p.Elem())
				}
				if n, ok := t.(*types.Named); ok {
					localRecv = n.Obj().Name()
				}
			}
		}
	}
	return fmt.Sprintf("{ kind := %s, recv := %s, index := %s, indirect := %v, ptrRecv := %v, addrHasMethod := %v, localRecv := %s }",
		kind, x.typ(sel.Recv()), list(index), sel.Indirect(), ptrRecv, addrHas, q(localRecv))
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
		return fmt.Sprintf("(.assignOp .%s %s %s %s)", binOps[assignOps[s.Tok]], x.expr(s.Lhs[0]),
			x.expr(s.Rhs[0]), x.assignable(s.Lhs[0], s.Rhs[0]))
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
		if ok && d.Tok == token.TYPE {
			return ".typeDecl"
		}
		if ok && d.Tok == token.CONST {
			var names []ast.Expr
			for _, spec := range d.Specs {
				for _, n := range spec.(*ast.ValueSpec).Names {
					names = append(names, n)
				}
			}
			return "(.constDecl " + x.exprs(names) + ")"
		}
		if !ok || d.Tok != token.VAR {
			return unsupportedStmt("a declaration other than var, const or type")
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
		switch {
		case s.Tok == token.BREAK && s.Label == nil:
			return ".brk"
		case s.Tok == token.CONTINUE && s.Label == nil:
			return ".cont"
		case s.Tok == token.BREAK:
			return "(.brkTo " + q(s.Label.Name) + ")"
		case s.Tok == token.CONTINUE:
			return "(.contTo " + q(s.Label.Name) + ")"
		case s.Tok == token.FALLTHROUGH:
			return ".fallthrough"
		}
		return unsupportedStmt("branch statement " + s.Tok.String())
	case *ast.RangeStmt:
		return fmt.Sprintf("(.range %s %s %v %s %s)", x.optExpr(s.Key), x.optExpr(s.Value),
			s.Tok == token.DEFINE, x.expr(s.X), x.stmts(s.Body.List))
	case *ast.LabeledStmt:
		return "(.labeled " + q(s.Label.Name) + " " + x.stmt(s.Stmt) + ")"
	case *ast.SwitchStmt:
		var tag types.Type = types.Typ[types.Bool]
		if s.Tag != nil {
			tag = x.info.TypeOf(s.Tag)
		}
		return "(.switch " + x.optStmt(s.Init) + " " + x.optExpr(s.Tag) + " " + x.caseClauses(s.Body, tag) + ")"
	case *ast.TypeSwitchStmt:
		bind := "none"
		var y ast.Expr
		switch a := s.Assign.(type) {
		case *ast.ExprStmt:
			y = a.X.(*ast.TypeAssertExpr).X
		case *ast.AssignStmt:
			bind = "(some " + q(a.Lhs[0].(*ast.Ident).Name) + ")"
			y = a.Rhs[0].(*ast.TypeAssertExpr).X
		}
		return "(.typeSwitch " + x.optStmt(s.Init) + " " + bind + " " + x.expr(y) + " " +
			x.caseClauses(s.Body, nil) + ")"
	case *ast.GoStmt:
		return "(.go " + x.expr(s.Call) + ")"
	case *ast.DeferStmt:
		return "(.dfr " + x.expr(s.Call) + ")"
	case *ast.SendStmt:
		return "(.send " + x.expr(s.Chan) + " " + x.expr(s.Value) + ")"
	case *ast.SelectStmt:
		var cs []string
		for _, c := range s.Body.List {
			c := c.(*ast.CommClause)
			body := x.stmts(c.Body)
			switch comm := c.Comm.(type) {
			case nil:
				cs = append(cs, "(.dflt "+body+")")
			case *ast.SendStmt:
				cs = append(cs, "(.send "+x.expr(comm.Chan)+" "+x.expr(comm.Value)+" "+body+")")
			case *ast.ExprStmt:
				r := ast.Unparen(comm.X).(*ast.UnaryExpr)
				cs = append(cs, "(.recv "+x.expr(r.X)+" "+x.infoOf(r)+" none [] "+body+")")
			case *ast.AssignStmt:
				r := ast.Unparen(comm.Rhs[0]).(*ast.UnaryExpr)
				cs = append(cs, fmt.Sprintf("(.recv %s %s (some %v) %s %s)", x.expr(r.X), x.infoOf(r),
					comm.Tok == token.DEFINE, x.exprs(comm.Lhs), body))
			}
		}
		return "(.select " + list(cs) + ")"
	}
	return unsupportedStmt(fmt.Sprintf("statement %T", s))
}

// caseClauses exports the clauses of a switch with tag type tag (nil for a type switch).
func (x *exporter) caseClauses(body *ast.BlockStmt, tag types.Type) string {
	var cs []string
	for _, c := range body.List {
		c := c.(*ast.CaseClause)
		l := "none"
		if c.List != nil {
			l = "(some " + x.exprs(c.List) + ")"
		}
		var as []string
		if tag != nil {
			for _, e := range c.List {
				t := x.info.TypeOf(e)
				as = append(as, fmt.Sprintf("(%v, %v)", types.AssignableTo(t, tag), types.AssignableTo(tag, t)))
			}
		}
		cs = append(cs, "(.mk "+l+" "+list(as)+" "+x.stmts(c.Body)+")")
	}
	return list(cs)
}

// assignable exports whether the type of a is assignable to b's, and b's to a's.
func (x *exporter) assignable(a, b ast.Expr) string {
	ta, tb := x.info.TypeOf(a), x.info.TypeOf(b)
	if ta == nil || tb == nil {
		return "false false"
	}
	return fmt.Sprintf("%v %v", types.AssignableTo(ta, tb), types.AssignableTo(tb, ta))
}

// fieldParams exports the parameters of a function literal: their names from the
// syntax, as funcLit translates them (paramList), and their types.
func (x *exporter) fieldParams(fs *ast.FieldList, t *types.Tuple) string {
	var ps []string
	i := 0
	for _, f := range fs.List {
		names := f.Names
		if len(names) == 0 {
			names = []*ast.Ident{ast.NewIdent("_")}
		}
		for _, n := range names {
			ps = append(ps, fmt.Sprintf("{ name := %s, ty := %s }", q(n.Name), x.typ(t.At(i).Type())))
			i++
		}
	}
	return list(ps)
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
	if d.Name.Name == "_" {
		return fmt.Sprintf("(.unsupported %s %s)", q("function "+d.Name.Name), x.pos(d))
	}
	fn := x.info.Defs[d.Name].(*types.Func)
	goName := util.FuncName(fn)
	declName := d.Name.Name
	isInit := d.Recv == nil && d.Name.Name == "init"
	if isInit {
		goName = fmt.Sprintf("init.%d", x.inits)
		declName = goName
		x.inits++
	}
	// the body of a function the config does not translate is not exported (Lean goose
	// only names such a function): a smaller export, not a decision
	translated := x.filter == nil || x.filter.GetAction(goName) == declfilter.Translate
	sig := fn.Type().(*types.Signature)
	tparams := sig.TypeParams()
	recv := "none"
	if sig.Recv() != nil {
		tparams = sig.RecvTypeParams()
		rt := types.Unalias(sig.Recv().Type())
		if p, ok := rt.(*types.Pointer); ok {
			rt = types.Unalias(p.Elem())
		}
		named, ok := rt.(*types.Named)
		if !ok {
			return fmt.Sprintf("(.unsupported %s %s)", q("a method of an unnamed type"), x.pos(d))
		}
		name := "_"
		if f := d.Recv.List[0]; len(f.Names) > 0 {
			name = f.Names[0].Name
		}
		recv = fmt.Sprintf("(some { name := %s, ty := %s, typeName := %s })", q(name),
			x.typ(sig.Recv().Type()), q(named.Obj().Name()))
	}
	var tps []string
	for i := range tparams.Len() {
		tp := tparams.At(i)
		tps = append(tps, fmt.Sprintf("{ name := %s, constraint := %s }", q(tp.Obj().Name()),
			x.typ(tp.Constraint().Underlying())))
	}
	body := "none"
	if d.Body != nil && translated {
		body = "(some " + x.stmts(d.Body.List) + ")"
	}
	// the type declarations in its body (goose translates them as package-level types)
	var lts []string
	if translated {
		for _, g := range util.TypeDecls(d) {
			for _, sp := range g.Specs {
				lts = append(lts, x.typeSpec(sp.(*ast.TypeSpec)))
			}
		}
	}
	localTypes := list(lts)
	doc := ""
	if d.Doc != nil {
		doc = strings.TrimSuffix(d.Doc.Text(), "\n")
	}
	return fmt.Sprintf(`(.func {
  name := %s
  recv := %s
  isInit := %v
  typeParams := %s
  params := %s
  variadic := %v
  results := %s
  body := %s
  localTypes := %s
  hasBody := %v
  doc := %s
  pos := %s })`, q(declName), recv, isInit, list(tps), x.params(sig.Params()), sig.Variadic(),
		x.params(sig.Results()), body, localTypes, d.Body != nil, q(doc), x.pos(d.Name))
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
// Export is the Lean term of the package pkg, with its goose config (nil: translate
// everything) and the declaration filter goose derives from it (util.ExtendFilter).
func Export(pkg *packages.Package, config *declfilter.FilterConfig, filter declfilter.DeclFilter,
	models *util.Models, configDir string) string {
	x := &exporter{pkg: pkg, info: pkg.TypesInfo, named: map[*types.TypeName]bool{}, filter: filter,
		config: config, models: models, varIds: map[*types.Var]int{}}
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
				switch d.Tok {
				case token.IMPORT:
					continue
				case token.CONST:
					s = x.constDecl(d)
				case token.VAR:
					s = x.varDecl(d)
				case token.TYPE:
					s = x.typeDecl(d)
				default:
					s = fmt.Sprintf("(.unsupported %s %s)", q(d.Tok.String()+" declaration"), x.pos(d))
				}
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
			// the path as the import spec writes it (a vendored package's differs)
			spec, _ := strconv.Unquote(s.Path.Value)
			imports = append(imports, fmt.Sprintf("{ path := %s, name := %s, spec := %s }",
				q(n.Imported().Path()), q(n.Imported().Name()), q(spec)))
		}
	}
	// error, the one predeclared named type with an underlying type
	x.note(types.Universe.Lookup("error").Type().(*types.Named))
	// everything else first, then the declarations of every named type that mentions
	initOrder, allTypes, queries := x.initOrder(), x.allTypes(), x.layoutQueries()
	fmt.Fprintf(&b, "def typeDecls : List TypeDecl := [\n  %s]\n\n", strings.Join(x.typeDecls(), ",\n  "))
	fmt.Fprintf(&b, "def initOrder : List Initializer := %s\n\n", initOrder)
	fmt.Fprintf(&b, "def allTypes : List TypeDef := %s\n\n", allTypes)
	fmt.Fprintf(&b, "def layoutQueries : List LayoutQuery := %s\n\n", queries)
	fmt.Fprintf(&b, "def config : Config :=\n  %s\n\n", x.configTerm())
	fmt.Fprintf(&b, "def layoutModelled : List String := %s\n\n", x.layoutModelled())
	fmt.Fprintf(&b, "def depSkips : List (String × List (String × String)) := %s\n\n", x.depSkips(imports, configDir))
	fmt.Fprintf(&b, "def sharedLoopVars : List (String × String) := %s\n\n", x.sharedLoopVars())
	fmt.Fprintf(&b, "def pkg : Package where\n  path := %s\n  name := %s\n  imports := %s\n  decls := %s\n  typeDecls := typeDecls\n  config := config\n  initOrder := initOrder\n  allTypes := allTypes\n  layoutQueries := layoutQueries\n  layoutModelled := layoutModelled\n  depSkips := depSkips\n  sharedLoopVars := sharedLoopVars\n  leanRoots := %s\n\n",
		q(pkg.PkgPath), q(pkg.Name), list(imports), list(declNames), leanRoots())
	fmt.Fprintf(&b, "end Perennial.GoSource.%s\n", LeanNamespace(pkg.PkgPath))
	return b.String()
}

func strList(xs []string) string {
	var qs []string
	for _, x := range xs {
		qs = append(qs, q(x))
	}
	return list(qs)
}

// configTerm is the package's goose config (declfilter.FilterConfig), as Lean goose
// reads it (Perennial/Goose/Filter.lean): the patterns of translate (with its default),
// imports and trusted, the skip entries, the bootstrap header, and the translate_types flags
// (Lean goose computes the names they add: extendedNames).
func (x *exporter) configTerm() string {
	c := x.config
	if c == nil {
		// every declaration translated, every import kept (goose-ast -all)
		return "{ translate := [\"*\"], imports := [\"*\"] }"
	}
	translate := c.ToTranslate
	if len(translate) == 0 {
		translate = []string{"*"}
	}
	imports := c.Imports
	if len(imports) == 0 {
		imports = []string{"*"}
	}
	var skips []string
	for _, e := range c.Skip {
		for _, n := range e.Names {
			skips = append(skips, fmt.Sprintf("(%s, %s)", q(n), q(e.Reason)))
		}
	}
	boot := "none"
	if c.Bootstrap.Enabled {
		boot = "(some " + strList(c.Bootstrap.Prelude) + ")"
	}
	var entries []string
	for _, e := range c.Skip {
		entries = append(entries, fmt.Sprintf("(%s, %s)", strList(e.Names), q(e.Reason)))
	}
	return fmt.Sprintf("{ translate := %s, imports := %s, trusted := %s, skip := %s, skipEntries := %s, bootstrap := %s, translateTypes := %v, translateTypesExceptStructs := %v }",
		strList(translate), strList(imports), strList(c.Trusted), list(skips), list(entries), boot,
		c.TranslateTypes, c.TranslateTypesExceptStructs)
}

// leanRoots are goose's -lean-root mappings (glang.LeanRoots), sorted.
func leanRoots() string {
	var ps []string
	for k := range glang.LeanRoots {
		ps = append(ps, k)
	}
	sort.Strings(ps)
	var rs []string
	for _, k := range ps {
		rs = append(rs, fmt.Sprintf("(%s, %s)", q(k), q(glang.LeanRoots[k])))
	}
	return list(rs)
}

// commentText is the text of a comment group (ast.CommentGroup.Text) without its last
// newline, "" if there is none.
func commentText(c *ast.CommentGroup) string {
	if c == nil {
		return ""
	}
	return strings.TrimSuffix(c.Text(), "\n")
}

// constDecl exports a package-level const declaration: each spec's constants, with their
// types and values, and its line comment.
func (x *exporter) constDecl(d *ast.GenDecl) string {
	var specs []string
	for _, sp := range d.Specs {
		sp := sp.(*ast.ValueSpec)
		var names []string
		for _, n := range sp.Names {
			names = append(names, fmt.Sprintf("{ name := %s, info := %s }", q(n.Name), x.infoOf(n)))
		}
		specs = append(specs, fmt.Sprintf("{ names := %s, comment := %s }", list(names), q(commentText(sp.Comment))))
	}
	return "(.consts " + list(specs) + ")"
}

// varName exports a package variable declared at its identifier n (or the object v).
func (x *exporter) varName(name string, t types.Type, pos token.Pos) string {
	p := x.pkg.Fset.Position(pos)
	return fmt.Sprintf("{ name := %s, ty := %s, blankName := %s }", q(name), x.typ(t),
		q(declfilter.BlankName(p.Filename, p.Line)))
}

// declSource is the Go declaration s, `var X = ...`, on one line (goose's skip.go).
func (x *exporter) declSource(s *ast.ValueSpec) string {
	var b strings.Builder
	if err := printer.Fprint(&b, x.pkg.Fset, s); err != nil {
		panic(err)
	}
	return "var " + strings.Join(strings.Fields(b.String()), " ")
}

// varDecl exports a package-level var declaration: each spec's variables, whether it has
// initializers, its source on one line, and whether its initializers declare types.
func (x *exporter) varDecl(d *ast.GenDecl) string {
	var specs []string
	for _, sp := range d.Specs {
		sp := sp.(*ast.ValueSpec)
		var names []string
		for _, n := range sp.Names {
			names = append(names, x.varName(n.Name, x.info.TypeOf(n), n.Pos()))
		}
		specs = append(specs, fmt.Sprintf("{ names := %s, hasValues := %v, source := %s, declaresTypes := %v }",
			list(names), sp.Values != nil, q(x.declSource(sp)), len(util.TypeDecls(sp)) > 0))
	}
	return "(.vars " + list(specs) + ")"
}

// initOrder exports the package's variable initializers in initialization order
// (types.Info.InitOrder). The initializer of variables none of which the config translates
// is not exported (Lean goose does not read it).
func (x *exporter) initOrder() string {
	var inits []string
	for _, in := range x.info.InitOrder {
		var lhs []string
		translated := x.filter == nil
		for _, v := range in.Lhs {
			lhs = append(lhs, x.varName(v.Name(), v.Type(), v.Pos()))
			if x.filter != nil && x.filter.GetAction(v.Name()) == declfilter.Translate {
				translated = true
			}
		}
		rhs := fmt.Sprintf("(.unsupported %s %s)", q("not translated (goose config)"), x.infoOf(in.Rhs))
		if translated {
			rhs = x.expr(in.Rhs)
		}
		inits = append(inits, fmt.Sprintf("{ lhs := %s, rhs := %s }", list(lhs), rhs))
	}
	return list(inits)
}

// typeDecl exports a package-level type declaration.
func (x *exporter) typeDecl(d *ast.GenDecl) string {
	var specs []string
	for _, sp := range d.Specs {
		specs = append(specs, x.typeSpec(sp.(*ast.TypeSpec)))
	}
	return "(.types " + list(specs) + ")"
}

// typeSpec exports a type spec: the type it declares (a defined type or an alias), its type
// parameters, its definition as written (types.Info.TypeOf(spec.Type)), the type an alias
// denotes, and the method sets go/types computes of the defined type T (applied to its own
// type parameters) and of *T.
func (x *exporter) typeSpec(sp *ast.TypeSpec) string {
	obj := x.info.Defs[sp.Name].(*types.TypeName)
	var tparams *types.TypeParamList
	isAlias := false
	target := "(.unsupported \"not an alias\")"
	var mset, pmset []string
	isInterface := false
	switch t := obj.Type().(type) {
	case *types.Alias:
		isAlias = true
		tparams = t.TypeParams()
		target = x.typ(types.Unalias(t))
	case *types.Named:
		tparams = t.TypeParams()
		if tparams != nil && tparams.Len() > 0 {
			var targs []types.Type
			for i := range tparams.Len() {
				targs = append(targs, tparams.At(i))
			}
			inst, _ := types.Instantiate(nil, t, targs, false)
			t = inst.(*types.Named)
		}
		isInterface = types.IsInterface(t)
		mset = x.methodSet(types.NewMethodSet(t))
		pmset = x.methodSet(types.NewMethodSet(types.NewPointer(t)))
	}
	var tps []string
	if tparams != nil {
		for i := range tparams.Len() {
			tps = append(tps, q(tparams.At(i).Obj().Name()))
		}
	}
	return fmt.Sprintf("{ name := %s, isAlias := %v, typeParams := %s, defn := %s, target := %s, isInterface := %v, methodSet := %s, ptrMethodSet := %s, pos := %s }",
		q(sp.Name.Name), isAlias, list(tps), x.typ(x.info.TypeOf(sp.Type)), target, isInterface,
		list(mset), list(pmset), x.pos(sp.Name))
}

// methodSet exports a method set (types.MethodSet), in its order (by id).
func (x *exporter) methodSet(ms *types.MethodSet) []string {
	var out []string
	for i := range ms.Len() {
		sel := ms.At(i)
		f := sel.Obj().(*types.Func)
		var index []string
		for _, j := range sel.Index() {
			index = append(index, fmt.Sprint(j))
		}
		recvPtr, recvName := false, ""
		if r := f.Signature().Recv(); r != nil {
			rt := r.Type()
			if p, ok := rt.(*types.Pointer); ok {
				recvPtr = true
				rt = p.Elem()
			}
			if n, ok := types.Unalias(rt).(*types.Named); ok {
				recvName = n.Obj().Name()
			}
		}
		origin := ""
		if o := f.Origin(); o.Pkg() != nil && o.Pkg().Path() == x.pkg.PkgPath {
			origin = util.FuncName(o)
		}
		out = append(out, fmt.Sprintf("{ name := %s, id := %s, index := %s, sig := %s, recvPtr := %v, recvName := %s, origin := %s }",
			q(f.Name()), q(f.Id()), list(index), x.typ(sel.Type()), recvPtr, q(recvName), q(origin)))
	}
	return out
}

// allTypes exports every type declaration of the package's files, those in function bodies and
// initializers too (util.TypeDecls of each file): its name, whether it declares a defined type
// (not an alias), and its definition as written (what translate_types reads).
func (x *exporter) allTypes() string {
	var out []string
	for _, f := range x.pkg.Syntax {
		for _, d := range util.TypeDecls(f) {
			for _, sp := range d.Specs {
				sp := sp.(*ast.TypeSpec)
				obj := x.info.Defs[sp.Name].(*types.TypeName)
				x.specObjs = append(x.specObjs, obj)
				_, named := obj.Type().(*types.Named)
				out = append(out, fmt.Sprintf("{ name := %s, named := %v, defn := %s, pkgLevel := %v, pos := %s }",
					q(sp.Name.Name), named && !sp.Assign.IsValid(), x.typ(x.info.TypeOf(sp.Type)),
					obj.Parent() == obj.Pkg().Scope(), x.pos(sp.Name)))
			}
		}
	}
	return list(out)
}

// layoutQueries exports each unsafe.Sizeof, Alignof and Offsetof of the files (in any
// function), with the type whose layout it asks (goose's checkModelLayouts).
func (x *exporter) layoutQueries() string {
	var out []string
	for _, f := range x.pkg.Syntax {
		ast.Inspect(f, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok || len(call.Args) != 1 {
				return true
			}
			var id *ast.Ident
			switch fun := ast.Unparen(call.Fun).(type) {
			case *ast.Ident:
				id = fun
			case *ast.SelectorExpr:
				id = fun.Sel
			}
			b, ok := x.info.Uses[id].(*types.Builtin)
			if id == nil || !ok {
				return true
			}
			var t types.Type
			switch b.Name() {
			case "Sizeof", "Alignof":
				t = x.info.TypeOf(call.Args[0])
			case "Offsetof":
				if sel, ok := ast.Unparen(call.Args[0]).(*ast.SelectorExpr); ok {
					t = x.info.TypeOf(sel.X)
				}
			}
			if t != nil {
				out = append(out, fmt.Sprintf("{ builtin := %s, ty := %s, pos := %s }", q(b.Name()), x.typ(t), x.pos(call)))
			}
			return true
		})
	}
	return list(out)
}

// layoutModelled exports which of the named types the export mentions, and of the package's
// type declarations, a Go model changes the layout of (util.Models.LayoutModelled: computed
// from gc's layouts of the real and the model packages, which Lean goose does not have).
func (x *exporter) layoutModelled() string {
	seen := map[string]bool{}
	var out []string
	add := func(o *types.TypeName) {
		if n, ok := x.models.LayoutModelled(o); ok && !seen[n] {
			seen[n] = true
			out = append(out, q(n))
		}
	}
	for _, t := range x.namedOrder {
		add(t.Obj())
	}
	for _, o := range x.specObjs {
		add(o)
	}
	return list(out)
}

// depSkips exports the skip entries of the packages the package imports (from their goose
// configs: goose's skipReason reads them).
func (x *exporter) depSkips(imports []string, configDir string) string {
	var out []string
	if configDir == "" {
		return "[]"
	}
	seen := map[string]bool{}
	for _, imp := range x.pkg.Imports {
		p := imp.PkgPath
		if seen[p] {
			continue
		}
		seen[p] = true
		c, err := util.ReadConfig(configDir, p)
		if err != nil || len(c.Skip) == 0 {
			continue
		}
		var es []string
		for _, e := range c.Skip {
			for _, n := range e.Names {
				es = append(es, fmt.Sprintf("(%s, %s)", q(n), q(e.Reason)))
			}
		}
		out = append(out, fmt.Sprintf("(%s, %s)", q(p), list(es)))
	}
	sort.Strings(out)
	return list(out)
}

// sharedLoopVars exports the files whose Go language version (types.Info.FileVersions) is
// before go1.22, where a loop's iterations share its variables, with that version, by base name
// (goose's sharedLoopVarFiles).
func (x *exporter) sharedLoopVars() string {
	var out []string
	for _, f := range x.pkg.Syntax {
		if v := x.info.FileVersions[f]; v != "" && version.Compare(version.Lang(v), "go1.22") < 0 {
			out = append(out, fmt.Sprintf("(%s, %s)", q(fileBase(x.pkg.Fset.Position(f.Pos()).Filename)), q(v)))
		}
	}
	return list(out)
}
