/-
`time.Now`'s spec.
-/
module

public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- Spec of `time.Now`: some time `t`, from a reading `mono` of this machine's monotonic clock at
least the bound `r` held (signed; `machineClockLb`, the new bound `mono`). If `t` carries a
monotonic reading (`Time.hasMono`; it need not: the wall clock may be past 2157, or `mono` zero),
it is `mono - startNano`, for the value `s` of the global `startNano`. `Now` reads the globals
`startNano` and `Local`, hence the package's `isPkgInit`. -/
abbrev time.Now.spec : Prop :=
  ∀ (r : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb (L := hG.goose_localGS) r }}
      (App (Val (@! time.Now)) (Val #()))
    {{ (t : time.Time), RET #t;
        ∃ (mono s : w64), machineClockLb (L := hG.goose_localGS) mono ∗
          ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
          ⌜t.hasMono = true → t.ext' = mono - s⌝ }}

end spec

end Perennial
