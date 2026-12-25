/-
**An `io.Writer`'s `Write`, and the `*multiWriter` of `io.MultiWriter`** (`io/multi.go`): the
vocabulary of the specs of `io.MultiWriter` and of `(*multiWriter).Write`.

* `io.writeSpec w p dq bs P Q`: one call `w.Write(p)`, with `p` holding `bs`, takes `P` to `Q`.
* `io.writeOr S E`: what a call leaves, `S` if it wrote all of `p` without an error, else `E`.
* `io.ownMultiWriter l dq ws`: the `*multiWriter` at `l` writes to `ws`, in this order.
* `io.WriterArg`: an argument of `MultiWriter`, with the writers it stands for: itself, or, for a
  `*multiWriter`, the writers that one writes to (Go flattens them).
-/
module

public import Perennial.Proof.io.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace io

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **One call `w.Write(p)`** of the writer `w` with the bytes `bs` in `p` (the fraction `dq` of
them): from `P` it returns some `(n, err)` with `Q n err`, and gives `p` back unchanged, as
`io.Writer` asks ("Write must not modify the slice data, even temporarily. Implementations must not
retain p."). Nothing more is asked of `n` and `err`. -/
def writeSpec (w : GoInterfaceOk) (p : GoSlice) (dq : DFrac) (bs : List w8) (P : IProp GF)
    (Q : w64 → GoInterface → IProp GF) : IProp GF :=
  iprop(∀ Φ : val → IProp GF, P -∗ p ↦*{dq} bs -∗
    ▷ (∀ (n : w64) (err : GoInterface), p ↦*{dq} bs -∗ Q n err -∗ Φ (PairV #n #err)) -∗
    WP (App (Val #(methods w.ty go!"Write" w.v)) (Val #p)) {{ Φ }})

/-- What a call of `Write` with `m` bytes that returned `(n, err)` leaves: `S` if it wrote all of
them without an error, else `E n err`. -/
def writeOr (m : w64) (S : IProp GF) (E : w64 → GoInterface → IProp GF) (n : w64)
    (err : GoInterface) : IProp GF :=
  iprop((⌜n = m ∧ err = interface.nil⌝ ∗ S) ∨ (⌜¬ (n = m ∧ err = interface.nil)⌝ ∗ E n err))

/-- The `*multiWriter` at `l` writes to `ws`, in this order: its field `writers` (it has no other) and
the slice there, both at the fraction `dq`. -/
def ownMultiWriter (l : Loc) (dq : DFrac) (ws : List GoInterface) : IProp GF :=
  iprop(∃ sl : GoSlice, l.[multiWriter, go!"writers"] ↦{dq} sl ∗ sl ↦*{dq} ws)

/-- An argument of `io.MultiWriter`. -/
inductive WriterArg where
  /-- A writer that is not a `*multiWriter` (it may be `nil`, which panics only when written to). -/
  | leaf (w : GoInterface)
  /-- The `*multiWriter` at `l`, which writes to `ws` (`io.ownMultiWriter l dq ws`). -/
  | multi (l : Loc) (dq : DFrac) (ws : List GoInterface)

namespace WriterArg

/-- The argument as an `io.Writer` value. -/
def iface : WriterArg → GoInterface
  | leaf w => w
  | multi l _ _ => interface.mkOk (go.GoType.PointerType multiWriter.ty) #l

/-- The writers that the argument stands for. -/
def writers : WriterArg → List GoInterface
  | leaf w => [w]
  | multi _ _ ws => ws

/-- What `MultiWriter` needs of the argument: that a `leaf` is one, and the `*multiWriter`s, which
it reads. -/
def own : WriterArg → IProp GF
  | leaf w => iprop(⌜∀ v : val, w ≠ interface.mkOk (go.GoType.PointerType multiWriter.ty) v⌝)
  | multi l dq ws => ownMultiWriter l dq ws

theorem own_leaf (w : GoInterface) : (leaf w).own (GF := GF) =
    iprop(⌜∀ v : val, w ≠ interface.mkOk (go.GoType.PointerType multiWriter.ty) v⌝) := rfl

theorem own_multi (l : Loc) (dq : DFrac) (ws : List GoInterface) :
    (multi l dq ws).own (GF := GF) = ownMultiWriter l dq ws := rfl

end WriterArg

end defs

end io

end Perennial
