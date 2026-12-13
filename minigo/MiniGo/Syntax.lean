/-!
The abstract syntax of minigo programs: the body of a Go `main` function whose
variables all have type `uint64`. `cmd/minigo-ast` produces it from Go source.
-/

namespace MiniGo

abbrev Word := BitVec 64

/-- Go's `+`, `-`, `*`, `/` and `%` on `uint64`. -/
inductive BinOp
  | add | sub | mul | div | rem
  deriving Repr, DecidableEq

inductive Expr
  | lit (n : Word)
  | var (x : String)
  | bin (op : BinOp) (l r : Expr)
  deriving Repr, DecidableEq

inductive Stmt
  /-- `var x uint64 = init`, or `var x uint64` if there is no `init`. -/
  | decl (x : String) (init : Option Expr)
  /-- `x = e` -/
  | assign (x : String) (e : Expr)
  /-- `_ = e` -/
  | discard (e : Expr)
  deriving Repr, DecidableEq

abbrev Program := List Stmt

end MiniGo
