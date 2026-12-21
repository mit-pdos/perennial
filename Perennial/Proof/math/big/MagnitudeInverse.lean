/- Modular inverse for positive coprime magnitudes. -/
module

public import Perennial.Proof.math.big.IntegerInverse

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev magnitudeInverseFor (P : Int → Prop) : Prop :=
  ∀ (s g n : GoSlice) (ws gs ns : List w64), natNormalized ws →
    natNormalized gs → natNormalized ns → 0 < natValue gs → 0 < natValue ns →
    Int.gcd (natValue gs) (natValue ns) = 1 → P (natValue ns) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ g ↦* gs ∗ ownSliceCap w64 g (DFrac.own 1) ∗
        n ↦* ns ∗ ownSliceCap w64 n (DFrac.own 1) }}
      (App (App (Val (s @!! nat.ty @!! go!"modInverse")) (Val #g)) (Val #n))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, g ↦* gs ∗ ownSliceCap w64 g (DFrac.own 1) ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs < natValue ns ∧
          natValue gs * natValue rs % natValue ns = 1 % natValue ns⌝ }}

theorem wp_magnitudeInverseFor {P : Int → Prop}
    (inverse : signedInverseFor (GF := GF) (hG := hG) P) :
    magnitudeInverseFor (GF := GF) (hG := hG) P :=
    fun s g n ws gs ns nw ng nn hg hn hcop size => by
  wp_start as ⟨Hs, Hsc, Hg, Hgc, Hn, Hnc⟩
  wp_auto
  wp_alloc p as Hp
  wp_auto
  ihave Hp : ownInt p (natValue ws) $$ [Hp Hs Hsc]
  · unfold ownInt; iexists _, ws; iframe
    ipureintro; exact ⟨rfl, nw, fun _ => rfl⟩
  ihave Hn : ownInt «$a1_ptr» (natValue ns) $$ [«$a1» Hn Hnc]
  · unfold ownInt; iexists _, ns; iframe
    ipureintro; exact ⟨rfl, nn, fun _ => rfl⟩
  ihave Hg : argument (some (g, gs)) «$a0_ptr» (natValue gs) $$ [«$a0» Hg Hgc]
  · simp only [argument]; iframe; ipureintro; exact ⟨hg, trivial, ng⟩
  have call := inverse (some (g, gs)) p «$a0_ptr» «$a1_ptr» (natValue ws)
    (natValue gs) (natValue ns) (by omega) (by intro; omega)
    (by rw [show ((natValue ns).natAbs : Int) = natValue ns by omega]; exact size)
  simp only [hcop, ↓reduceIte, show ((natValue ns).natAbs : Int) = natValue ns by omega] at call
  wp_apply call $$ [$Hp $Hg $Hn] as %ret ⟨Hg, -, %he, %v, Hp, %hv⟩
  subst ret
  iunfold ownInt at Hp
  icases Hp with ⟨%r, %rs, Hp, Hr, Hrc, %hr⟩
  wp_auto
  simp only [argument]
  icases Hg with ⟨-, Hg, Hgc, -⟩
  iapply HΦ; iexists rs; iframe
  ipureintro
  have eq : natValue rs = v := by
    have := natValue_nonneg rs
    have := hr.1
    split at this <;> omega
  rw [eq]; exact ⟨hr.2.1, hv.2⟩


theorem wp_magnitudeInverse (inverse : signedInverse (GF := GF) (hG := hG))
    (s g n : GoSlice) (ws gs ns : List w64) (nw : natNormalized ws)
    (ng : natNormalized gs) (nn : natNormalized ns)
    (hg : 0 < natValue gs) (hn : 0 < natValue ns) (hcop : Int.gcd (natValue gs) (natValue ns) = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ g ↦* gs ∗ ownSliceCap w64 g (DFrac.own 1) ∗
        n ↦* ns ∗ ownSliceCap w64 n (DFrac.own 1) }}
      (App (App (Val (s @!! nat.ty @!! go!"modInverse")) (Val #g)) (Val #n))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, g ↦* gs ∗ ownSliceCap w64 g (DFrac.own 1) ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs < natValue ns ∧
          natValue gs * natValue rs % natValue ns = 1 % natValue ns⌝ }} :=
  wp_magnitudeInverseFor (P := fun _ => True)
    (fun src p l m z g n hn fg _ => inverse src p l m z g n hn fg)
    s g n ws gs ns nw ng nn hg hn hcop trivial

end Perennial.math.big
