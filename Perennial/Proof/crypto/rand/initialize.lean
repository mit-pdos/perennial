/-
The proof of `crypto/rand.initialize'`.
-/
module

public import Perennial.Spec.crypto.rand.initialize
public import Perennial.Spec.math.big.initialize
public import Perennial.Spec.io.initialize
public import Perennial.Spec.crypto.internal.boring.initialize
public import Perennial.Spec.crypto.internal.fips140.drbg.initialize
public import Perennial.Spec.crypto.internal.rand.initialize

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

theorem crypto.rand.initialize'.wp_proof
    (wp_boring_initialize : crypto.internal.boring.initialize'.spec (GF := GF) (hG := hG))
    (wp_drbg_initialize : crypto.internal.fips140.drbg.initialize'.spec (GF := GF) (hG := hG))
    (wp_rand_initialize : crypto.internal.rand.initialize'.spec (GF := GF) (hG := hG))
    (wp_io_initialize : io.initialize'.spec (GF := GF) (hG := hG))
    (wp_big_initialize : math.big.initialize'.spec (GF := GF) (hG := hG)) :
    crypto.rand.initialize'.spec (GF := GF) (hG := hG) := by
  intro Hoff get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc as HR
  wp_apply wp_big_initialize _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hbig⟩
  wp_apply wp_io_initialize _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hio⟩
  wp_apply wp_rand_initialize Hoff _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hrand⟩
  wp_apply wp_drbg_initialize Hoff _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hdrbg⟩
  wp_apply_core wp_boring_initialize _ Hinit.2.1 $$ Hown
  iintro ⟨Hown, #Hboring⟩
  -- `Reader = rand.Reader`
  ihave #HiR := crypto.internal.rand.isInit_access $$ Hrand
  wp_pures
  wp_load
  wp_pures
  wp_store
  ipersist HR
  wp_auto
  iframe Hown
  is_pkg_init_finish
  imodintro
  unfold crypto.rand.isInitialized crypto.rand.Reader
  iexact HR

end proof

end Perennial
