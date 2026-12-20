/-
The proof of `sync.mapLookup` (the Go model of `sync.Map`, `goose/model/overlay/sync/map.go`) at a
string key: its walk of the immutable list from `h` finds the newest entry of the key, the key's value
in the contents the list denotes.
-/
module

public import Perennial.Spec.sync.mapLookup

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

theorem sync.mapLookup.wp_proof : sync.mapLookup.spec (GF := GF) (hG := hG) := by
  intro h es k
  wp_start as #Hl
  wp_auto
  ihave HI : (∃ (p : Loc) (es' : List sync.MapEnt), "e" ∷ e_ptr ↦ p ∗ "#Hl" ∷ sync.mapList (GF := GF) p es' ∗
      "%Hes" ∷ ⌜sync.mapDenote es !! k = sync.mapDenote es' !! k⌝ : IProp GF) $$ [e]
  · iexists h, es
    isplitl [e]
    · iexact e
    isplitr
    · iexact Hl
    ipureintro; rfl
  wp_for HI
  cases es' with
  | nil =>
    isimp only [sync.mapList] at Hl
    icases Hl with %Hp
    subst Hp
    simp only [_root_.decide_true, Bool.not_true, intoVal_eq_iff, Bool.false_eq_true, decide_false,
      ↓reduceIte]
    wp_auto
    have h0 : sync.mapDenote [] !! k = none := by simp [sync.mapDenote]
    rw [Hes, h0]
    simp only [Option.getD_none, Option.isSome_none]
    iapply HΦ
    itrivial
  | cons en es'' =>
    isimp only [sync.mapList] at Hl
    icases Hl with ⟨%nx, #He, #Hl'⟩
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ He
    simp only [Hnn, decide_false, Bool.not_false, _root_.decide_true, ↓reduceIte]
    wp_auto
    rw [sync.mapDenote_lookup] at Hes
    wp_if_destruct
    · simp only [↓reduceIte] at Hes
      cases hd : en.deleted
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at Hes
        wp_auto
        wp_for_post
        rw [Hes]
        simp only [Option.getD_some, Option.isSome_some]
        iapply HΦ
        itrivial
      · simp only [hd, ↓reduceIte] at Hes
        wp_auto
        wp_for_post
        rw [Hes]
        simp only [Option.getD_none, Option.isSome_none]
        iapply HΦ
        itrivial
    · simp only [sync.mapEntVal]
      wp_for_post
      iframe
      iexists nx, es''
      iframe
      isplitr
      · iexact Hl'
      ipureintro
      rw [Hes]
      simp [Ne.symm Hif]

end proof

end Perennial
