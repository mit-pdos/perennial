/- Initialization stores `_K` and calls `fips140.CAST`, which skips the test with FIPS mode off. -/
module

public import Perennial.Spec.crypto.internal.fips140.sha256.initialize
public import Perennial.Spec.crypto.internal.fips140.CAST
public import Perennial.Spec.bytes.initialize
public import Perennial.Spec.crypto.internal.fips140.initialize
public import Perennial.Spec.crypto.internal.fips140deps.byteorder.initialize
public import Perennial.Spec.errors.initialize
public import Perennial.Spec.hash.initialize
public import Perennial.Spec.math.bits.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.sha256.Assumptions]

theorem crypto.internal.fips140.sha256.initialize'.wp_proof
    (wp_bytes_initialize : bytes.initialize'.spec (GF := GF) (hG := hG))
    (wp_fips140_initialize : crypto.internal.fips140.initialize'.spec (GF := GF) (hG := hG))
    (wp_errors_initialize : errors.initialize'.spec (GF := GF) (hG := hG))
    (wp_byteorder_initialize : crypto.internal.fips140deps.byteorder.initialize'.spec (GF := GF) (hG := hG))
    (wp_hash_initialize : hash.initialize'.spec (GF := GF) (hG := hG))
    (wp_bits_initialize : math.bits.initialize'.spec (GF := GF) (hG := hG))
    (wp_CAST : crypto.internal.fips140.CAST.spec (GF := GF) (hG := hG)) :
    crypto.internal.fips140.sha256.initialize'.spec (GF := GF) (hG := hG) := by
  intro Hoff get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoArray w32 64) _K (go.ArrayType 64 go.uint32) as HK
  wp_apply wp_bits_initialize _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hbits⟩
  wp_apply wp_hash_initialize _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hhash⟩
  wp_apply wp_byteorder_initialize _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hbyteorder⟩
  wp_apply wp_errors_initialize _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Herrors⟩
  wp_apply wp_fips140_initialize Hoff _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hfips140⟩
  wp_apply wp_bytes_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Hbytes⟩
  ipersist HK
  wp_func_call
  wp_call
  rw [recv_eq_func_mk BAnon BAnon]
  wp_apply wp_CAST _ _ (by decide)
  iframe Hown
  is_pkg_init_finish
  imodintro
  unfold crypto.internal.fips140.sha256.isInit crypto.internal.fips140.sha256.roundConstants
  iexact HK

end proof

end Perennial
