/-
The proof of `bytes.initialize'`.
-/
module

public import Perennial.Spec.bytes.initialize
public import Perennial.Spec.errors.initialize
public import Perennial.Spec.errors.New
public import Perennial.Spec.io.initialize
public import Perennial.Spec.internal.bytealg.initialize
public import Perennial.Spec.unicode.initialize
public import Perennial.Spec.unicode.utf8.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

theorem bytes.initialize'.wp_proof
    (wp_errors_initialize : errors.initialize'.spec (GF := GF) (hG := hG))
    (wp_io_initialize : io.initialize'.spec (GF := GF) (hG := hG))
    (wp_bytealg_initialize : internal.bytealg.initialize'.spec (GF := GF) (hG := hG))
    (wp_utf8_initialize : unicode.utf8.initialize'.spec (GF := GF) (hG := hG))
    (wp_unicode_initialize : unicode.initialize'.spec (GF := GF) (hG := hG))
    (wp_New : errors.New.spec (GF := GF) (hG := hG)) :
    bytes.initialize'.spec (GF := GF) (hG := hG) := by
  intro get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoArray w8 256) asciiSpace (go.ArrayType 256 go.uint8) as _
  repeat (wp_apply wp_GlobalAlloc (V := GoInterface) _ go.error as _)
  wp_apply wp_unicode_initialize _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Huc⟩
  wp_apply wp_bytealg_initialize _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hba⟩
  wp_apply wp_utf8_initialize _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hu8⟩
  wp_apply wp_io_initialize _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hio⟩
  wp_apply wp_errors_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Herrors⟩
  repeat (wp_apply wp_New as %_ _)
  iframe Hown
  is_pkg_init_finish

end proof

end Perennial
