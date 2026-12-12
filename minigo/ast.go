// Package minigo is a compiler from a tiny subset of Go to RV64IM Linux
// binaries, meant as the subject of a compiler-correctness proof. README.md
// defines the language.
package minigo

// Expr is an expression; every expression has type uint64. Op says which
// fields are meaningful:
//
//	OpLit                    the constant Val
//	OpVar                    the variable with index Val
//	'+', '-', '*', '/', '%'  L and R
type Expr struct {
	Op  byte
	Val uint64
	L   *Expr
	R   *Expr
}

const (
	OpLit byte = 'n'
	OpVar byte = 'v'
)

// Discard is the Dst of `_ = e`.
const Discard uint64 = 1<<64 - 1

// Stmt evaluates E and stores it in the variable with index Dst, or drops it
// if Dst is Discard. Declarations and assignments are both Stmts: variables
// are numbered in the order they are declared, and `var x uint64` is
// `var x uint64 = 0`.
type Stmt struct {
	Dst uint64
	E   *Expr
}

// Error is a compile error.
type Error struct {
	Line uint64
	Msg  string
}

// Compile translates the source of a program to an ELF executable.
func Compile(src []byte) ([]byte, *Error) {
	toks, err := lex(src)
	if err != nil {
		return nil, err
	}
	prog, err := parse(toks)
	if err != nil {
		return nil, err
	}
	return elf(genProg(prog)), nil
}
