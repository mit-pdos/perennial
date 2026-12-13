// Command minigo-ast translates a minigo program, Go source on standard input,
// to a Lean file on standard output that defines its syntax tree (a
// MiniGo.Program) and a main function that compiles it.
//
// It is the trusted front end of the compiler in minigo/MiniGo: the Go standard
// library parses and type-checks the source, and translate accepts the subset of
// Go that ../../README.md describes.
package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"strconv"
	"strings"
)

type translator struct {
	fset *token.FileSet
	info types.Info
}

// unsupported is the panic value with which the translator rejects a program.
type unsupported struct{ error }

func (t *translator) reject(n ast.Node, format string, args ...any) {
	panic(unsupported{fmt.Errorf("%s: %s", t.fset.Position(n.Pos()), fmt.Sprintf(format, args...))})
}

// translate returns the MiniGo.Program of a Go source file, as a Lean term.
func translate(filename string, src []byte) (prog string, err error) {
	t := &translator{
		fset: token.NewFileSet(),
		info: types.Info{
			Types: make(map[ast.Expr]types.TypeAndValue),
			Defs:  make(map[*ast.Ident]types.Object),
			Uses:  make(map[*ast.Ident]types.Object),
		},
	}
	f, err := parser.ParseFile(t.fset, filename, src, parser.SkipObjectResolution)
	if err != nil {
		return "", err
	}
	if _, err := new(types.Config).Check(f.Name.Name, t.fset, []*ast.File{f}, &t.info); err != nil {
		return "", err
	}
	defer func() {
		if r := recover(); r != nil {
			u, ok := r.(unsupported)
			if !ok {
				panic(r)
			}
			err = u
		}
	}()
	return t.file(f), nil
}

func (t *translator) file(f *ast.File) string {
	if f.Name.Name != "main" {
		t.reject(f.Name, "the package must be main")
	}
	var body *ast.BlockStmt
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Name.Name != "main" || fn.Body == nil {
			t.reject(d, "the only declaration must be func main")
		}
		body = fn.Body
	}
	if body == nil {
		t.reject(f.Name, "no func main")
	}
	if len(body.List) == 0 {
		return "[]"
	}
	var stmts []string
	for _, s := range body.List {
		stmts = append(stmts, t.stmt(s))
	}
	return "[\n  " + strings.Join(stmts, ",\n  ") + "\n]"
}

func (t *translator) stmt(s ast.Stmt) string {
	switch s := s.(type) {
	case *ast.DeclStmt:
		d := s.Decl.(*ast.GenDecl)
		if d.Tok != token.VAR || len(d.Specs) != 1 {
			break
		}
		spec := d.Specs[0].(*ast.ValueSpec)
		if len(spec.Names) != 1 {
			t.reject(spec, "only one variable can be declared at a time")
		}
		x := t.declared(spec.Names[0])
		if len(spec.Values) == 0 {
			return ".decl " + x + " none"
		}
		return ".decl " + x + " (some " + t.expr(spec.Values[0]) + ")"
	case *ast.AssignStmt:
		if len(s.Lhs) != 1 || len(s.Rhs) != 1 {
			t.reject(s, "only one variable can be assigned at a time")
		}
		x, ok := s.Lhs[0].(*ast.Ident)
		if !ok {
			t.reject(s.Lhs[0], "only variables can be assigned")
		}
		switch {
		case s.Tok == token.DEFINE:
			return ".decl " + t.declared(x) + " (some " + t.expr(s.Rhs[0]) + ")"
		case s.Tok == token.ASSIGN && x.Name == "_":
			return ".discard " + t.expr(s.Rhs[0])
		case s.Tok == token.ASSIGN:
			return ".assign " + strconv.Quote(x.Name) + " " + t.expr(s.Rhs[0])
		}
	}
	t.reject(s, "unsupported statement")
	return ""
}

// declared returns the name of the variable that x declares.
func (t *translator) declared(x *ast.Ident) string {
	if x.Name == "_" {
		t.reject(x, "a variable must have a name; use _ = e")
	}
	if obj := t.info.Defs[x]; !isUint64(obj.Type()) {
		t.reject(x, "%s has type %s; only uint64 is supported", x.Name, obj.Type())
	}
	return strconv.Quote(x.Name)
}

func isUint64(ty types.Type) bool {
	return types.Identical(ty, types.Typ[types.Uint64])
}

var binOps = map[token.Token]string{
	token.ADD: ".add", token.SUB: ".sub", token.MUL: ".mul", token.QUO: ".div", token.REM: ".rem",
}

func (t *translator) expr(e ast.Expr) string {
	tv := t.info.Types[e]
	if !isUint64(tv.Type) {
		t.reject(e, "expression has type %s; only uint64 is supported", tv.Type)
	}
	if tv.Value != nil {
		v, exact := constant.Uint64Val(constant.ToInt(tv.Value))
		if !exact {
			t.reject(e, "constant %s is not a uint64", tv.Value)
		}
		return fmt.Sprintf("(.lit %d)", v)
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return t.expr(e.X)
	case *ast.Ident:
		return "(.var " + strconv.Quote(e.Name) + ")"
	case *ast.BinaryExpr:
		if op, ok := binOps[e.Op]; ok {
			return "(.bin " + op + " " + t.expr(e.X) + " " + t.expr(e.Y) + ")"
		}
	}
	t.reject(e, "unsupported expression")
	return ""
}

func main() {
	src, err := io.ReadAll(os.Stdin)
	if err == nil {
		var prog string
		prog, err = translate("<stdin>", src)
		if err == nil {
			_, err = fmt.Printf("import MiniGo\n\nopen MiniGo\n\ndef program : Program := %s\n\n"+
				"def main : List String → IO UInt32 := MiniGo.main program\n", prog)
		}
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "minigo-ast:", err)
		os.Exit(1)
	}
}
