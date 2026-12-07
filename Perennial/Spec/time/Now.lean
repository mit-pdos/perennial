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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- Spec of `time.Now`: some time `t`, from a reading of this machine's clock: the wall clock's
seconds `sec` and the monotonic reading `mono`, at least the bound `r` held (signed;
`machineClockLb`, the new bound `mono`). If `t` carries a monotonic reading (`Time.hasMono`), it is
`mono - startNano`, for the value `s` of the global `startNano`. It does whenever `mono` is not zero
and `sec` is in Go's window (`wallMonoWindow`: 1885 to 2157); otherwise it need not. `Now` reads
the globals `startNano` and `Local`, hence the package's `isPkgInit`. -/
abbrev time.Now.spec : Prop :=
  ∀ (r : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb (L := hG.goose_localGS) r }}
      (App (Val (@! time.Now)) (Val #()))
    {{ (t : time.Time), RET #t;
        ∃ (sec mono s : w64), machineClockLb (L := hG.goose_localGS) mono ∗
          ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
          ⌜t.hasMono = true → t.ext' = mono - s⌝ ∗
          ⌜mono ≠ W64 0 → time.wallMonoWindow sec → t.hasMono = true⌝ }}

end spec

end Perennial
