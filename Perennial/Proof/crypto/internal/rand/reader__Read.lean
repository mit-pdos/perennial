/-
The proof of `crypto.internal.rand.reader.Read`.
-/
module

public import Perennial.Spec.crypto.internal.rand.reader__Read
public import Perennial.Spec.crypto.internal.fips140.drbg.Read

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.rand.Assumptions]

theorem crypto.internal.rand.reader.Read.wp_proof
    (wp_drbg_Read : crypto.internal.fips140.drbg.Read.spec (GF := GF) (hG := hG)) :
    crypto.internal.rand.reader.Read.spec (GF := GF) (hG := hG) := by
  intro r p xs
  wp_start as Hp
  wp_auto
  wp_apply wp_drbg_Read $$ [$Hp] as ⟨%ys, %Hys, Hp⟩
  iapply HΦ
  iexists ys
  iframe Hp
  ipureintro; exact Hys

end proof

end Perennial
