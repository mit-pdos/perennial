/-
`crypto.rand.Read`'s spec.
-/
module

public import Perennial.Proof.crypto.rand.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.rand.Assumptions]

/-- `crypto/rand.Read(b)`, `Reader` being the default reader (`isPkgInit`): it fills `b` and
returns `len(b), nil` (or ends the process, as Go does on a failed read of the kernel's random
source). The bytes are arbitrary: their distribution is not modelled. -/
abbrev crypto.rand.Read.spec : Prop :=
  ∀ (b : GoSlice) (xs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.rand ∗ b ↦* xs }}
      (App (Val (@! Read)) (Val #b))
    {{ RET (PairV #b.len #interface.nil);
        ∃ ys : List w8, ⌜ys.length = xs.length⌝ ∗ b ↦* ys }}

end spec

end Perennial
