/-
The proof of `internal.reflectcore.sliceSetLen`.
-/
module

public import Perennial.Spec.internal.reflectcore.sliceSetLen_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.sliceSetLen.wp_proof :
    internal.reflectcore.sliceSetLen.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ q s n hn hc
  wp_start as Hq
  wp_auto
  simp only [show (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧ sint.Z n ≤ sint.Z s.cap
    from ⟨by word, by word, hc⟩, ↓reduceIte]
  wp_auto
  iapply HΦ
  iexact Hq

end proof

end Perennial
