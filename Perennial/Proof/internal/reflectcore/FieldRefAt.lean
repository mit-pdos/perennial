/-
The proof of `internal.reflectcore.FieldRefAt`.
-/
module

public import Perennial.Spec.internal.reflectcore.FieldRefAt
public import Perennial.Golang.Theory.Reflect

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.FieldRefAt.wp_proof :
    internal.reflectcore.FieldRefAt.spec (GF := GF) (hG := hG) := by
  intro S fs _ _ V _ _ l i fd hl hi hfd hb hs
  wp_start
  wp_apply wp_FieldRefAt (V := V) l i fd hl hi hfd hb hs
  iapply HΦ
  itrivial

end proof

end Perennial
