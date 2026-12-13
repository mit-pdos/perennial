import MiniGo.Syntax
import MiniGo.Elf

/-!
The compiler. The generated code keeps everything in a frame of 256 8-byte
slots, which `sp` points to: the variable declared `i`-th is in slot `i`, and
the temporaries of a statement are in the slots after those of the variables
declared so far. The code of an expression leaves its value in `t0`, and uses
`t1`. The only jump skips the division-by-zero exit.
-/

namespace MiniGo

open Instr Reg

def numSlots : Nat := 256

/-- The offset of slot `i` from `sp`. -/
def slotOffset (i : Nat) : BitVec 12 := BitVec.ofNat 12 (8 * i)

/-- The slot of `x`, given the variables declared so far. -/
def slotOf (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (slotOf x ys).map (· + 1)

/-- Exit with the given status. This is the only system call, number 93. -/
def genExit (status : BitVec 12) : List Instr :=
  [addi a0 zero status, addi a7 zero 93, ecall]

/-- The exit status of a Go program that panics. -/
def panicStatus : BitVec 12 := 2

/-- Set `t0` to `n`, 11 bits at a time, since `addi` sign-extends its 12-bit
immediate. -/
def genLit (n : Word) : List Instr :=
  let low : BitVec 12 := (n.extractLsb' 0 11).setWidth 12
  if n < 2048 then
    [addi t0 zero low]
  else
    genLit (n >>> 11) ++ [slli t0 t0 11, addi t0 t0 low]
termination_by n.toNat
decreasing_by
  have : (2048 : Word).toNat = 2048 := rfl
  simp only [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *
  omega

/-- Set `t0` to `t1 op t0`, or panic. -/
def genOp : BinOp → List Instr
  | .add => [add t0 t1 t0]
  | .sub => [sub t0 t1 t0]
  | .mul => [mul t0 t1 t0]
  | .div => [bne t0 zero 8] ++ genExit panicStatus ++ [divu t0 t1 t0]
  | .rem => [bne t0 zero 8] ++ genExit panicStatus ++ [remu t0 t1 t0]

/-- Set `t0` to the value of an expression, using the slots from `tmp` on for
temporaries. -/
def genExpr (vars : List String) (tmp : Nat) : Expr → Option (List Instr)
  | .lit n => some (genLit n)
  | .var x => do
    let i ← slotOf x vars
    some [ld t0 sp (slotOffset i)]
  | .bin op l r => do
    guard (tmp < numSlots)
    let codeL ← genExpr vars tmp l
    let codeR ← genExpr vars (tmp + 1) r
    some (codeL ++ [sd t0 sp (slotOffset tmp)] ++
      codeR ++ [ld t1 sp (slotOffset tmp)] ++ genOp op)

/-- The code of a statement, and the variables declared after it. -/
def genStmt (vars : List String) : Stmt → Option (List Instr × List String)
  | .decl x init => do
    guard (x ∉ vars ∧ vars.length < numSlots)
    let code ← genExpr vars vars.length (init.getD (.lit 0))
    some (code ++ [sd t0 sp (slotOffset vars.length)], vars ++ [x])
  | .assign x e => do
    let i ← slotOf x vars
    let code ← genExpr vars vars.length e
    some (code ++ [sd t0 sp (slotOffset i)], vars)
  | .discard e => do
    let code ← genExpr vars vars.length e
    some (code, vars)

def genStmts (vars : List String) : Program → Option (List Instr)
  | [] => some (genExit 0)
  | s :: p => do
    let (code, vars) ← genStmt vars s
    let rest ← genStmts vars p
    some (code ++ rest)

/-- The instructions of a program: allocate the frame, then run the statements. -/
def genProgram (p : Program) : Option (List Instr) := do
  let code ← genStmts [] p
  some (addi sp sp (-2048) :: code)

/-- The bytes of a RISC-V Linux executable for `p`. Fails if `p` uses an
undeclared variable, declares one twice, or needs more than `numSlots` slots. -/
def compile (p : Program) : Option (List Byte) := do
  let code ← genProgram p
  some (elf (assemble code))

end MiniGo
