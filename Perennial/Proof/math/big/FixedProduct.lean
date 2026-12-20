/-
Multiplication into an existing buffer. Recursive division needs access to
the zero words above the normalized product for the subsequent subtraction.
-/
module

public import Perennial.Proof.math.big.Operand
public import Perennial.Spec.math.big.nat__make
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.basicMul
public import Perennial.Spec.math.big.mulAddVWW
public import Perennial.Spec.math.big.nat__norm

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The returned slice is a prefix. When the original words were zero,
even the entire buffer represents the result, including unused words. -/
structure FixedResult (z r : GoSlice) (zs rs : List w64) (value : Int) : Prop where
  prefix_eq : r = slice.slice z w64 (W64 0) r.len
  bounds : 0 ≤ sint.Z r.len ∧ sint.Z r.len ≤ sint.Z z.len
  normal : natNormalized (rs.take (sint.nat r.len))
  result : natValue (rs.take (sint.nat r.len)) = value
  cleared : natValue zs = 0 → natValue rs = value

omit [GooseSemantics] in
theorem FixedResult.empty (s z : GoSlice) (zs : List w64)
    (hs : z = slice.slice s w64 (W64 0) z.len) (hl : 0 ≤ sint.Z z.len) :
    FixedResult (GF := GF) (hG := hG) z (slice.slice s w64 (W64 0) (W64 0)) zs zs 0 := by
  constructor
  · rw [(slice_prefix_len _ _).1, hs, slice_slice_zero _ _ _ _ (by decide)]
  · rw [(slice_prefix_len _ _).1]; word
  · rw [(slice_prefix_len _ _).1, show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    unfold natNormalized; decide
  · rw [(slice_prefix_len _ _).1, show sint.nat (W64 0) = 0 from rfl, List.take_zero]; rfl
  exact id

omit [GooseSemantics] in
theorem FixedResult.extend {t r : GoSlice} {k : w64} {ts rs : List w64} {v : Int}
    (hr : FixedResult (GF := GF) (hG := hG) (slice.slice t w64 (W64 0) k) r
      (ts.take (sint.nat k)) rs v)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z t.len)
    (l : (ts.take (sint.nat k)).length = sint.nat k) (lr : rs.length = sint.nat k) :
    FixedResult (GF := GF) (hG := hG) t r ts (rs ++ ts.drop (sint.nat k)) v := by
  obtain ⟨he', hb, hnorm, hval, hc⟩ := hr
  rw [(slice_prefix_len _ _).1] at hb
  rw [slice_slice_zero _ _ _ _ (by decide)] at he'
  constructor
  · exact he'
  · omega
  · rw [List.take_append_of_le_length (by word)]; exact hnorm
  · rw [List.take_append_of_le_length (by word)]; exact hval
  intro hzero
  have split := natValue_append (ts.take (sint.nat k)) (ts.drop (sint.nat k))
  rw [List.take_append_drop, hzero, l] at split
  have := natValue_nonneg (ts.take (sint.nat k))
  have := Int.mul_nonneg (show 0 ≤ radix (sint.nat k) from Int.pow_nonneg (by decide))
    (natValue_nonneg (ts.drop (sint.nat k)))
  rw [natValue_append, lr, hc (by omega)]
  omega

variable [package_sem : math.big.Assumptions]

theorem wp_zero_word (s : GoSlice) (hs : 0 ≤ sint.Z s.cap) :
    {{ (iprop(True) : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"setWord")) (Val #(W64 0)))
    {{ RET #(slice.slice s w64 (W64 0) (W64 0)); True }} := by
  wp_start as _
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  iapply HΦ
  ipureintro; trivial

theorem wp_mulAddWW_fixed
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (s z x : GoSlice) (zs xs : List w64) (dx : DFrac) (y : w64)
    (hs : z = slice.slice s w64 (W64 0) z.len)
    (hl : zs.length = xs.length + 1) (hx : 0 < xs.length) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dx} xs }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mulAddWW")) (Val #x)) (Val #y)) (Val #(W64 0)))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dx} xs ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs * uint.Z y)⌝ }} := by
  wp_start as ⟨Hz, Hx⟩
  ihave %lz := ownSlice_len $$ Hz
  ihave %lx := ownSlice_len $$ Hx
  ihave %wz := ownSlice_wf $$ Hz
  have hc : z.cap = s.cap := by rw [hs, (slice_prefix_len _ _).2]
  rw [hc] at wz
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · wp_method_call
    wp_auto
    wp_apply wp_zero_word s (by omega)
    iapply HΦ
    iexists zs
    iframe
    ipureintro
    rw [show uint.Z (W64 0) = 0 from rfl, Int.mul_zero]
    exact FixedResult.empty _ _ _ hs wz.1
  wp_method_call
  wp_auto
  have he : x.len + W64 1 = z.len := by word
  rw [he]
  wp_apply wp_make s z.len wz.1 (.inl (by omega)) as %a Ha
  rw [ite_eq_left (show sint.Z z.len ≤ sint.Z s.cap by omega)]
  icases Ha with %ha
  rw [← hs] at ha
  subst a

  have hb : 0 ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z z.len := by word
  let lo := slice.slice z w64 (W64 0) x.len
  let m := sint.nat x.len
  have lm : (zs.take m).length = m := by rw [List.length_take]; unfold m; omega
  icases (ownSlice_split_all x.len z _ zs hb).1 $$ Hz with ⟨Hlo, Htop⟩
  ihave %hne := words_ne lo x (zs.take m) xs dx (by unfold m at *; omega) hx $$ [$Hlo $Hx]
  rw [ite_eq_left (by word)]
  wp_auto
  have h := wp_mulAddVWW lo x (zs.take m) xs dx y (W64 0)
    (slice_prefix_len _ _).1.symm (fun e => absurd e hne)
  simp only [otherWords, ite_eq_right hne] at h
  wp_apply h $$ [$Hlo $Hx] as %c ⟨%rs, Hlo, Hx, %hv⟩
  ihave %lr := ownSlice_len $$ Hlo
  have le : rs.length = m := by rw [lr.1, (slice_prefix_len _ _).1]
  ihave Hz := combine_words z x.len rs _ le hb $$ [$Hlo $Htop]
  rw [ite_eq_left (by word)]
  wp_apply wp_store_slice_index z (sint.Z x.len) _ c $$ [Hz] as Hz
  · iframe; ipureintro; rw [List.length_append, List.length_drop, le]; unfold m at *; word
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp
    (show (zs.drop m).length = 1 by rw [List.length_drop]; unfold m; omega)
  rw [hw, List.set_append_right _ _ (Nat.le_of_eq le), le, Nat.sub_self, show [w].set 0 c = [c] from rfl]
  wp_method_call
  wp_auto
  wp_apply wp_norm z (rs ++ [c]) _ $$ Hz as %r ⟨Hz, %hr⟩
  iapply HΦ
  iexists rs ++ [c]
  iframe
  ipureintro
  have hval : natValue (rs ++ [c]) = natValue xs * uint.Z y := by
    rw [natValue_snoc, le, ← lm, hv, show uint.Z (W64 0) = 0 from rfl, Int.add_zero]
  exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.trans hval, fun _ => hval⟩


/-- The capacity endpoints compared by alias are distinct. -/
def apart (s x : GoSlice) : Prop :=
  ¬ (0 < sint.Z s.cap ∧ 0 < sint.Z x.cap ∧
    sliceIndexRef w64 (sint.Z s.cap - 1) s = sliceIndexRef w64 (sint.Z x.cap - 1) x)

set_option maxHeartbeats 1000000 in
theorem wp_mul_fixed_ordered_small
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (p : Loc) (s z x y : GoSlice) (zs xs ys : List w64) (dx dy : DFrac)
    (hs : z = slice.slice s w64 (W64 0) z.len)
    (hx : apart (GF := GF) (hG := hG) s x) (hy : apart (GF := GF) (hG := hG) s y)
    (hl : zs.length = xs.length + ys.length) (hord : ys.length ≤ xs.length) (hn : ys.length < 40) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs * natValue ys)⌝ }} := by
  wp_start as ⟨Hz, Hx, Hy⟩
  ihave %lz := ownSlice_len $$ Hz
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  ihave %wz := ownSlice_wf $$ Hz
  have hc : z.cap = s.cap := by rw [hs, (slice_prefix_len _ _).2]
  rw [hc] at wz
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_false (show ¬ sint.Z x.len < sint.Z y.len by word)]
  wp_auto

  by_cases hzero : ys = []
  · have ey : y.len = W64 0 := by rw [hzero] at ly; simp only [List.length_nil] at ly; word
    by_cases ex : x.len = W64 0
    all_goals first | rw [decide_eq_true ex] | rw [decide_eq_false ex]
    all_goals
      wp_auto
      try rw [decide_eq_true ey]; wp_auto
      rw [ite_eq_left (by word)]
      wp_auto
      iapply HΦ
      iexists zs
      iframe
      ipureintro
      rw [hzero, natValue, Int.mul_zero]
      exact FixedResult.empty _ _ _ hs wz.1
  have hpos : 0 < ys.length := by cases ys <;> first | contradiction | simp
  rw [decide_eq_false (show x.len ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show y.len ≠ W64 0 by word)]
  wp_auto

  by_cases ey : y.len = W64 1
  · rw [decide_eq_true ey]
    wp_auto
    have h1 : ys.length = 1 := by word
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp h1
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index y (sint.Z (W64 0)) [w] dy w (by decide) $$ [Hy] as Hy
    · iframe; ipureintro; rfl
    wp_method_call
    wp_auto
    wp_apply wp_mulAddWW_fixed wp_make wp_mulAddVWW wp_norm s z x zs xs dx w hs (by omega)
      (by omega) $$ [$Hz $Hx] as %r ⟨%rs, Hz, Hx, %hr⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    simpa [natValue] using hr
  rw [decide_eq_false ey]
  wp_auto
  wp_apply wp_alias s x
  rw [decide_eq_false hx]
  wp_auto
  wp_apply wp_alias s y
  rw [decide_eq_false hy]
  wp_auto
  wp_method_call
  wp_auto

  have he : x.len + y.len = z.len := by word
  rw [he]
  wp_apply wp_make s z.len wz.1 (.inl (by omega)) as %a Ha
  rw [ite_eq_left (show sint.Z z.len ≤ sint.Z s.cap by omega)]
  icases Ha with %ha
  rw [← hs] at ha
  subst a
  icases big_of_init $$ Hpkg with ⟨-, -, -, #Hthreshold, -, -⟩
  wp_auto
  rw [decide_eq_true (show sint.Z y.len < sint.Z (W64 40) by word)]
  wp_auto
  wp_apply wp_basicMul z x y zs xs ys dx dy (by word) (by omega)
    $$ [$Hz $Hx $Hy] as ⟨%rs, Hz, Hx, Hy, %hv⟩
  wp_method_call
  wp_auto
  wp_apply wp_norm z rs _ $$ Hz as %r ⟨Hz, %hr⟩
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.trans hv, fun _ => hv⟩

set_option maxHeartbeats 1000000 in
theorem wp_mul_fixed_small
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (p : Loc) (s z x y : GoSlice) (zs xs ys : List w64) (dx dy : DFrac)
    (hs : z = slice.slice s w64 (W64 0) z.len)
    (hx : apart (GF := GF) (hG := hG) s x) (hy : apart (GF := GF) (hG := hG) s y)
    (hl : zs.length = xs.length + ys.length) (hn : Min.min xs.length ys.length < 40) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs * natValue ys)⌝ }} := by
  have ordered := wp_mul_fixed_ordered_small wp_alias wp_make wp_mulAddVWW wp_norm wp_basicMul
  by_cases hord : ys.length ≤ xs.length
  · exact ordered p s z x y zs xs ys dx dy hs hx hy hl hord (by omega)
  wp_start as ⟨Hz, Hx, Hy⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_true (show sint.Z x.len < sint.Z y.len by word)]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply ordered p s z y x zs ys xs dy dx hs hy hx (by omega) (by omega) (by omega)
    $$ [$Hz $Hy $Hx] as %r ⟨%rs, Hz, Hy, Hx, %hr⟩
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  rw [Int.mul_comm]; exact hr

end Perennial.math.big
