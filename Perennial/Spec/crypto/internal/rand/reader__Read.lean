/-
`crypto.internal.rand.reader.Read`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.rand.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.rand.Assumptions]

/-- `reader.Read(p)`, the default reader's `Read` (`drbg.Read(p)`): it fills `p` and returns
`len(p), nil` (or ends the process). -/
abbrev crypto.internal.rand.reader.Read.spec : Prop :=
  ∀ (r : reader) (p : GoSlice) (xs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.rand ∗ p ↦* xs }}
      (App (Val #(methods reader.ty go!"Read" #r)) (Val #p))
    {{ RET (PairV #p.len #interface.nil);
        ∃ ys : List w8, ⌜ys.length = xs.length⌝ ∗ p ↦* ys }}

end spec

end Perennial
