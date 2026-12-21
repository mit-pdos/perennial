/-
The specification of `math/big.writeMultiple`.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- The state records the concatenation of the byte strings supplied to Write.
The writer may return a short count or an error. Go ignores both. -/
abbrev math.big.formatWriter (r : GoInterfaceOk) (S : GoString → IProp GF) : Prop :=
  ∀ (out : GoString) (b : GoSlice) (bs : GoString),
    {{ S out ∗ b ↦* bs }}
      (App (Val #(methods r.ty go!"Write" r.v)) (Val #b))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); S (out ++ bs) ∗ b ↦* bs }}

/-- Write the given text count times, with no writes for empty text or nonpositive count. -/
abbrev math.big.writeMultiple.spec : Prop :=
  ∀ (r : GoInterfaceOk) (S : GoString → IProp GF), math.big.formatWriter (hG := hG) r S →
    ∀ (out text : GoString) (count : w64),
    {{ S out }}
      (App (App (App (Val (@! writeMultiple)) (Val #(interface.ok r))) (Val #text)) (Val #count))
    {{ RET #(); S (out ++ (List.replicate (sint.nat count) text).flatten) }}

end spec

end Perennial
