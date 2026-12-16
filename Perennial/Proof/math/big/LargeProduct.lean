/- Multiplication of large magnitudes with unequal or equal lengths. -/
module

public import Perennial.Proof.math.big.ChunkLoop
public import Perennial.Proof.math.big.WordBounds
public import Perennial.Proof.math.big.BitUpdate

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev equalProduct (N : Nat) : Prop :=
  ∀ (p : Loc) (b : GoSlice) (F : IProp GF) (z x y : GoSlice)
    (zs xs ys : List w64) (dx dy : DFrac),
    xs.length = ys.length → zs.length = 2 * ys.length → zs.length ≤ N → 40 ≤ ys.length →
    apart (GF := GF) (hG := hG) z x → apart (GF := GF) (hG := hG) z y →
    ProductFrame b F z x y xs ys dx dy →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
        F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (App (Val (@! karatsuba)) (Val #p)) (Val #z)) (Val #x)) (Val #y))
    {{ RET #(); ∃ rs : List w64, stackAfter p b ∗ F ∗ z ↦* rs ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ ⌜natValue rs = natValue xs * natValue ys⌝ }}

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem wp_mul_large {N : Nat} (mul : fixedMul (GF := GF) (hG := hG) N)
    (kar : equalProduct (GF := GF) (hG := hG) (N+1))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (p : Loc) (b : GoSlice) (F : IProp GF) (s z x y : GoSlice)
    (zs xs ys : List w64) (dx dy : DFrac)
    (hs : z = slice.slice s w64 (W64 0) z.len)
    (hx : apart (GF := GF) (hG := hG) s x) (hy : apart (GF := GF) (hG := hG) s y)
    (hl : zs.length = xs.length + ys.length) (hord : ys.length ≤ xs.length)
    (hn : 40 ≤ ys.length) (hN : zs.length ≤ N+1) (frame : ProductFrame b F z x y xs ys dx dy) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
       F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ F ∗ z ↦* rs ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs * natValue ys)⌝ }} := by
  wp_start as ⟨Hp, HF, Hz, Hx, Hy⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  ihave %lz := ownSlice_len $$ Hz
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wz := ownSlice_wf $$ Hz
  ihave %by' := words_bound $$ Hy
  unfold maxAddr at by'
  ihave %hp : ⌜p ≠ null⌝ $$ [Hp]
  · icases (stackAfter_view p b).1 $$ Hp with ⟨%a, Hp, -⟩
    iapply typedPointsto_not_null $$ Hp
  have hc : z.cap = s.cap := by rw [hs, (slice_prefix_len _ _).2]
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_false (show ¬ sint.Z x.len < sint.Z y.len by word)]
  wp_auto
  rw [decide_eq_false (show x.len ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show y.len ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show y.len ≠ W64 1 by word)]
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
  rw [hc] at wz
  wp_apply wp_make s z.len wz.1 (.inl (by omega)) as %a Ha
  rw [ite_eq_left (show sint.Z z.len ≤ sint.Z s.cap by omega)]
  icases Ha with %ha
  rw [← hs] at ha
  subst a
  icases big_of_init $$ Hpkg with ⟨-, -, -, #Hthreshold, -, -⟩
  wp_auto
  rw [decide_eq_false (show ¬ sint.Z y.len < sint.Z (W64 40) by word)]
  wp_auto
  rw [decide_eq_false hp]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  let k := W64 2 * y.len
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len := by unfold k; word
  have lk : sint.nat k = 2 * ys.length := by unfold k; word
  have ha : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z x.len := by word
  have fr := (frame.prefix_output k (zs.drop (sint.nat k)) hk).slice_left _ _ ha
  have cut := ownSlice_slice (GF := GF) _ _ x dx xs ha
  icases cut.1 $$ Hx with ⟨Hlo, Hmid, Hhi⟩
  icases (ownSlice_split_all k z _ zs hk).1 $$ Hz with ⟨Hz, Htail⟩
  have lmid : subslice (sint.nat (W64 0)) (sint.nat y.len) xs = xs.take ys.length := by
    rw [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero, ← ly.1]
  have lk' : (zs.take (sint.nat k)).length = 2 * ys.length := by rw [List.length_take]; omega
  have az : apart (GF := GF) (hG := hG) z x := by
    rw [hs]; exact (apart_slice x s _ _ (by word) hx.symm).symm
  have ay : apart (GF := GF) (hG := hG) z y := by
    rw [hs]; exact (apart_slice y s _ _ (by word) hy.symm).symm
  have ax' := apart_slice z x (W64 0) y.len (by word) az
  wp_apply kar p b _ _ _ y (zs.take (sint.nat k)) _ ys dx dy
    (by rw [lmid, List.length_take]; omega) lk' (by omega) hn
    (apart_slice _ z _ _ (by word) ax'.symm).symm
    (apart_slice _ z _ _ (by word) ay.symm).symm fr
    $$ [$Hp $HF $Htail $Hlo $Hhi $Hz $Hmid $Hy]
    as ⟨%rs, Hp, ⟨⟨HF, Htail⟩, Hlo, Hhi⟩, Hz, Hmid, Hy, %hval⟩

  rw [show sint.nat (W64 0) = 0 from rfl] at cut
  ihave Hx := cut.2 $$ [$Hlo $Hmid $Hhi]
  rw [lmid] at hval
  ihave %lr := ownSlice_len $$ Hz
  rw [(slice_prefix_len _ _).1] at lr
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    wp_auto
    wp_apply wp_slice_clear $$ Htail as Htail
    wp_apply wp_save_after wp_save p b $$ Hp as Hp
    ihave Hz := combine_words z k rs _ lr.1 hk $$ [$Hz $Htail]
    let init := rs ++ List.replicate (zs.drop (sint.nat k)).length (W64 0)
    have cov := frame.borrow init
    have li : init.length = xs.length + ys.length := by
      simp only [init, List.length_append, List.length_replicate, List.length_drop]; omega
    have vi : natValue init = natValue (xs.take ys.length) * natValue ys := by
      unfold init; rw [natValue_pad]; exact hval
    ihave Hcov : (F ∗ z ↦* init ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys : IProp GF) $$ [HF Hz Hx Hy]
    · unfold init; iframe
    wp_apply wp_push_after wp_nat p b _ k hk.1 (by unfold k; word) cov
      $$ [$Hp $Hcov] as %t ⟨%ts, %sb, Ht, %ht, Hp, He, HF, Hz, Hx, Hy⟩
    ihave %lt := ownSlice_len $$ Ht
    ihave Hp : (stackAfter p sb : IProp GF) $$ [Hp]
    · unfold stackAfter; ileft; iframe
    wp_bind (App (App (App (Val doFor) _) _) _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ z ∗ stackAfter p sb ∗
        stackExtension b sb t ∗ F ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ ∃ (out buf : List w64),
        z ↦* out ∗ t ↦* buf ∗ ⌜natValue out = natValue xs * natValue ys⌝)))
        $$ [i m n stk x y z t Hp He HF Hz Hx Hy Ht]
    · have loop := wp_chunkLoop mul wp_addTo i_ptr m_ptr n_ptr stk_ptr x_ptr y_ptr z_ptr t_ptr
        p b sb F z x y t init xs ys ts dx dy frame (by rw [ht.1, ht.2]) (by rw [lt.1,ht.1,lk])
        (by word) li vi
      unfold chunkLoop at loop
      iapply loop $$ Hpkg i m n stk x y z t Hp He HF Hz Hx Hy Ht
    iintro %ret ⟨%hex, z, Hp, He, HF, Hx, Hy, %out, %buf, Hz, Ht, %ho⟩
    subst ret
    wp_auto
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    wp_apply wp_norm z out _ $$ Hz as %r ⟨Hz, %hr⟩
    ihave Hrel := release_extension b sb t buf $$ [$He $Ht]
    wp_apply wp_release wp_restore p b sb $$ [$Hp $Hrel] as Hp
    iapply HΦ
    iexists out
    iframe
    ipureintro
    exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.trans ho, fun _ => ho⟩
  have eq : ys.length = xs.length := by word
  rw [eq, List.take_length] at hval
  ihave Hz := combine_words z k rs _ lr.1 hk $$ [$Hz $Htail]
  rw [List.drop_eq_nil_of_le (show zs.length ≤ sint.nat k by omega), List.append_nil]
  wp_method_call
  wp_auto
  wp_apply wp_norm z rs _ $$ Hz as %r ⟨Hz, %hr⟩
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.trans hval, fun _ => hval⟩

/-- Recursive products in the loop use strictly smaller total width.
The first equal-width product may still need the full current width. -/
theorem fixedMul_succ {N : Nat} (mul : fixedMul (GF := GF) (hG := hG) N)
    (kar : equalProduct (GF := GF) (hG := hG) (N+1))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG)) :
    fixedMul (GF := GF) (hG := hG) (N+1) :=
    fun p b F s z x y zs xs ys dx dy hs hx hy hl hN frame => by
  by_cases small : Min.min xs.length ys.length < 40
  · iintro %Φ ⟨#Hpkg, Hp, HF, Hz, Hx, Hy⟩ HΦ
    wp_apply wp_mul_fixed_small wp_alias wp_make wp_mulAddVWW wp_norm wp_basicMul
      p s z x y zs xs ys dx dy hs hx hy hl small $$ [$Hz $Hx $Hy] as %r ⟨%rs, Hz, Hx, Hy, %hr⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro; exact hr
  have ordered := wp_mul_large mul kar wp_alias wp_make wp_norm wp_save wp_restore wp_nat wp_addTo
  by_cases hord : ys.length ≤ xs.length
  · exact ordered p b F s z x y zs xs ys dx dy hs hx hy hl hord (by omega) hN frame
  wp_start as ⟨Hp, HF, Hz, Hx, Hy⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_true (show sint.Z x.len < sint.Z y.len by word)]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply ordered p b F s z y x zs ys xs dy dx hs hy hx (by omega) (by omega) (by omega) hN
    frame.swap $$ [$Hp $HF $Hz $Hy $Hx] as %r ⟨%rs, Hp, HF, Hz, Hy, Hx, %hr⟩
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  rw [Int.mul_comm]; exact hr

end Perennial.math.big
