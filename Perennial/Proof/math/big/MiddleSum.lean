/- Karatsuba adds each outer product to its signed middle term. -/
module

public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- The squaring path sets the sign bit on the negated square even
when the two halves were equal. Accept that temporary negative zero. -/
theorem wp_add_middle
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : nat.sub.spec (GF := GF) (hG := hG))
    (u v : Loc) (z y : GoSlice) (sz : Bool) (zs ys : List w64) (dy : DFrac)
    (nz : natNormalized zs) (ny : natNormalized ys) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
       u ↦ Int'.mk sz z ∗ v ↦ Int'.mk false y ∗
       z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ y ↦*{dy} ys }}
      (App (App (Val (u @!! go.GoType.PointerType Int'.ty @!! go!"Add")) (Val #u)) (Val #v))
    {{ RET #u; ∃ (r : GoSlice) (rs : List w64) (sr : Bool),
       u ↦ Int'.mk sr r ∗ v ↦ Int'.mk false y ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing z r ∗ y ↦*{dy} ys ∗
       ⌜natNormalized rs ∧ (rs = [] → sr = false) ∧
         (if sr then -natValue rs else natValue rs) =
           (if sz then -natValue zs else natValue zs) + natValue ys⌝ }} := by
  wp_start as ⟨Hu, Hv, Hz, Hc, Hy⟩
  wp_auto
  wp_if_destruct
  rotate_left
  focus
    wp_method_call
    wp_auto
    wp_apply wp_cmp z y zs ys _ dy (fun _ => nz) (fun _ => ny) $$ [$Hz $Hy] as ⟨Hz, Hy⟩
    wp_if_destruct
  all_goals
    wp_method_call
    wp_auto
    ihave Hself : (operand none z zs : IProp GF) $$ []
    · simp only [operand]; ipureintro; trivial
    ihave Hy : (operand (some dy) y ys : IProp GF) $$ [Hy]
    · simp only [operand]; iframe
  focus
    have hle : natValue ys ≤ natValue zs := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
      contradiction
    wp_apply wp_sub z z y zs zs ys none (some dy) (by simp [sameInput]) (by simp [sameInput])
      nz ny hle $$ [$Hz $Hc $Hself $Hy] as %r ⟨%rs, Hr, Hrc, Hback, -, Hy, %hn⟩
  rotate_left
  focus
    have hle : natValue zs ≤ natValue ys := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_one_of_pos (by omega)] at Hif
      contradiction
    wp_apply wp_sub z y z zs ys zs (some dy) none (by simp [sameInput]) (by simp [sameInput])
      ny nz hle $$ [$Hz $Hc $Hy $Hself] as %r ⟨%rs, Hr, Hrc, Hback, Hy, -, %hn⟩
  rotate_left
  focus
    wp_apply wp_add z z y zs zs ys none (some dy) (by simp [sameInput]) (by simp [sameInput])
      nz ny z rfl rfl $$ [$Hz $Hc $Hself $Hy] as %r ⟨%rs, Hr, Hrc, Hback, -, Hy, %hn⟩
  all_goals
    simp only [operand]
    ihave %lr := ownSlice_len $$ Hr
    wp_if_destruct
    · iapply HΦ
      iexists r, rs, _
      iframe
      ipureintro
      refine ⟨hn.1, ?_, ?_⟩
      · intro he
        rw [he, List.length_nil] at lr <;> (exfalso; word)
      grind
    have he : rs = [] := List.eq_nil_of_length_eq_zero (by word)
    iapply HΦ
    iexists r, rs, _
    iframe
    ipureintro
    refine ⟨hn.1, fun _ => rfl, ?_⟩
    have hv : natValue rs = 0 := by rw [he]; rfl
    grind



/-- Keep the temporary's original slice available to the deferred stack
restore, even if either addition grows the middle magnitude. -/
def middle (t : GoSlice) (u : Loc) (m : Int) : IProp GF :=
  iprop(∃ (r : GoSlice) (rs : List w64) (sr : Bool),
    u ↦ Int'.mk sr r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing t r ∗
    ⌜natNormalized rs ∧ (if sr then -natValue rs else natValue rs) = m⌝)

omit package_sem in
theorem middle.start (t r : GoSlice) (u : Loc) (rs : List w64) (sr : Bool) (m : Int)
    (ht : t.cap = t.len) (he : r = slice.slice t w64 (W64 0) r.len)
    (hb : 0 ≤ sint.Z r.len ∧ sint.Z r.len ≤ sint.Z t.len)
    (hn : natNormalized (rs.take (sint.nat r.len)))
    (hm : (if sr then -natValue (rs.take (sint.nat r.len))
           else natValue (rs.take (sint.nat r.len))) = m) :
    (u ↦ Int'.mk sr r ∗ t ↦* rs : IProp GF) ⊢ middle t u m := by
  iintro ⟨Hu, Ht⟩
  ihave Hc : (ownSliceCap w64 t (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty t ht.symm (by omega)
  icases ownSlice_slice_with_cap (W64 0) r.len t rs ⟨by decide, by word, hb.2⟩
    $$ [$Ht $Hc] with ⟨-, Hr, Hrc⟩
  simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero, ← he]
  unfold middle
  iexists r, rs.take (sint.nat r.len), sr
  iframe
  isplit
  · unfold backing; ileft; ipureintro; exact he
  ipureintro; exact ⟨hn, hm⟩

theorem wp_add_outer
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : nat.sub.spec (GF := GF) (hG := hG))
    (u v : Loc) (t y a : GoSlice) (ys : List w64) (m : Int)
    (ht : 0 ≤ sint.Z t.len ∧ sint.Z t.len ≤ sint.Z t.cap)
    (he : a = slice.slice y w64 (W64 0) a.len)
    (hb : 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z y.len)
    (hn : natNormalized (ys.take (sint.nat a.len)))
    (hv : natValue (ys.take (sint.nat a.len)) = natValue ys) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ middle t u m ∗
       v ↦ Int'.mk false a ∗ y ↦* ys }}
      (App (App (Val (u @!! go.GoType.PointerType Int'.ty @!! go!"Add")) (Val #u)) (Val #v))
    {{ RET #u; middle t u (m + natValue ys) ∗ y ↦* ys }} := by
  unfold middle
  iintro %Φ ⟨#Hpkg, ⟨%z, %zs, %sz, Hu, Hz, Hc, Htz, %nz, %hm⟩, Hv, Hy⟩ HΦ
  have cut := ownSlice_split_all (GF := GF) a.len y (DFrac.own 1) ys hb
  rw [← he] at cut
  icases cut.1 $$ Hy with ⟨Ha, Htail⟩
  wp_apply wp_add_middle wp_cmp wp_add wp_sub u v z a sz zs _ _ nz hn
    $$ [$Hu $Hv $Hz $Hc $Ha] as ⟨%r, %rs, %sr, Hu, -, Hr, Hc, Hzr, Ha, %hr⟩
  ihave Hy := cut.2 $$ [$Ha $Htail]
  ihave Htr := backing.trans t z r ht $$ [$Htz $Hzr]
  iapply HΦ
  isplitr [Hy]; rotate_left
  · iexact Hy
  iexists r, rs, sr
  iframe
  ipureintro
  exact ⟨hr.1, by rw [hr.2.2, hm, hv]⟩


end Perennial.math.big
