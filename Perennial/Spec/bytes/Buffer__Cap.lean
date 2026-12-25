/-
`bytes.Buffer.Cap`'s spec (`buffer.go:101`).
-/
module

public import Perennial.Proof.bytes.BufferBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

/-- `b.Cap()` of a `*Buffer` holding the unread bytes `bs`: the capacity of its slice, which is at
least the number of unread bytes (so a buffer of capacity 0 is empty); the buffer is kept. -/
abbrev bytes.Buffer.Cap.spec : Prop :=
  ∀ (l : Loc) (bs : List w8),
    {{ bytes.ownBuffer (GF := GF) l bs }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"Cap")) (Val #()))
    {{ (n : w64), RET #n; bytes.ownBuffer l bs ∗ ⌜(bs.length : Int) ≤ sint.Z n⌝ }}

end spec

end Perennial
