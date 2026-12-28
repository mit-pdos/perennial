/-
The proof of `crypto/sha256.initialize'`.
-/
module

public import Perennial.Spec.crypto.sha256.initialize
public import Perennial.Spec.crypto.internal.boring.initialize
public import Perennial.Spec.crypto.internal.fips140.sha256.initialize
public import Perennial.Spec.hash.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] {ok : Sha256Filter} [HasSha256 ok]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha256.Assumptions]

theorem crypto.sha256.initialize'.wp_proof
    (wp_boring_initialize : crypto.internal.boring.initialize'.spec (GF := GF) (hG := hG))
    (wp_sha_initialize : crypto.internal.fips140.sha256.initialize'.spec (GF := GF) (hG := hG))
    (wp_hash_initialize : hash.initialize'.spec (GF := GF) (hG := hG)) :
    crypto.sha256.initialize'.spec (GF := GF) (hG := hG) := by
  intro Hoff get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_hash_initialize _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hhash⟩
  wp_apply wp_sha_initialize Hoff _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hsha⟩
  wp_apply wp_boring_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Hboring⟩
  -- init.0 registers the constructors outside the translated packages.
  repeat (first | wp_func_call | wp_call | wp_auto)
  iframe Hown
  is_pkg_init_finish

end proof

end Perennial
