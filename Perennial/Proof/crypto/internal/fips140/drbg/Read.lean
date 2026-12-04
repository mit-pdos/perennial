/-
The proof of `crypto.internal.fips140.drbg.Read`.
-/
module

public import Perennial.Spec.crypto.internal.fips140.drbg.Read
public import Perennial.Spec.crypto.internal.sysrand.Read

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.drbg.Assumptions]

theorem crypto.internal.fips140.drbg.Read.wp_proof
    (wp_sysrand_Read : crypto.internal.sysrand.Read.spec (GF := GF) (hG := hG)) :
    crypto.internal.fips140.drbg.Read.spec (GF := GF) (hG := hG) := by
  intro b xs
  wp_start as Hb
  ihave #Htr := crypto.internal.fips140.drbg.isInit_access $$ Hpkg
  ihave #HEnabled := crypto.internal.fips140.isInit_access $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply wp_sysrand_Read $$ [$Hb] as ⟨%ys, %Hys, Hb⟩
  iapply HΦ
  iexists ys
  iframe Hb
  ipureintro; exact Hys

end proof

end Perennial
