/-
The proof of `crypto.rand.Read`: the default reader's branch (`drbg.Read`); its `fatal` is unreachable,
since that branch sets no error.
-/
module

public import Perennial.Spec.crypto.rand.Read
public import Perennial.Spec.crypto.internal.rand.IsDefaultReader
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
variable [package_sem : crypto.rand.Assumptions]

theorem crypto.rand.Read.wp_proof
    (wp_IsDefaultReader : crypto.internal.rand.IsDefaultReader.spec (GF := GF) (hG := hG))
    (wp_drbg_Read : crypto.internal.fips140.drbg.Read.spec (GF := GF) (hG := hG)) :
    crypto.rand.Read.spec (GF := GF) (hG := hG) := by
  intro b xs
  wp_start as Hb
  ihave #HR := crypto.rand.isInitialized_access $$ Hpkg
  unfold crypto.rand.isInitialized
  wp_auto
  wp_apply wp_IsDefaultReader
  wp_apply wp_drbg_Read $$ [$Hb] as ⟨%ys, %Hys, Hb⟩
  iapply HΦ
  iexists ys
  iframe Hb
  ipureintro; exact Hys

end proof

end Perennial
