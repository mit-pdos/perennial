/- Recursive step for Go's Karatsuba multiplication algorithm. -/
module

public import Perennial.Proof.math.big.HalfDifference
public import Perennial.Proof.math.big.HalfProduct
public import Perennial.Proof.math.big.LargeProduct
public import Perennial.Proof.math.big.JoinProduct

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem wp_karatsuba_step
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (make : nat.make.spec (GF := GF) (hG := hG))
    (vec : subVV.spec (GF := GF) (hG := hG))
    (wordSub : subVW.spec (GF := GF) (hG := hG))
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (save : stack.save.spec (GF := GF) (hG := hG))
    (push : stack.nat.spec (GF := GF) (hG := hG))
    (restore : stack.restore.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (join : addTo.spec (GF := GF) (hG := hG))
    (N : Nat) (mul : fixedMul (GF := GF) (hG := hG) N) :
    equalProduct (GF := GF) (hG := hG) (N+1) :=
    fun p b F z x y zs xs ys dx dy eq hl hn h40 apartZX apartZY frame => by
  wp_start as ⟨Hp, HF, Hz, Hx, Hy⟩
  ihave %ly := ownSlice_len $$ Hy
  ihave %wy := ownSlice_wf $$ Hy
  ihave %lx := ownSlice_len $$ Hx
  ihave %lz := ownSlice_len $$ Hz
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wz := ownSlice_wf $$ Hz
  icases big_of_init $$ Hpkg with ⟨-, -, -, #Hkar, -⟩
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_true (show x.len = y.len by word)]
  wp_auto
  rw [decide_eq_true (show z.len = W64 2 * y.len by word)]
  wp_auto
  rw [decide_eq_false (show ¬sint.Z y.len < sint.Z (W64 40) by word)]
  wp_auto
  rw [decide_eq_false (show ¬sint.Z y.len < sint.Z (W64 2) by word)]
  wp_auto
  let k := (y.len + W64 1).sdiv (W64 2)
  let d := W64 2 * k
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.len := by unfold k; word
  have kd : sint.nat k = (xs.length + 1) / 2 := by unfold k; word
  have hd : 0 ≤ sint.Z d ∧ sint.Z d ≤ sint.Z z.len := by unfold d; word
  have ld : sint.nat d = 2 * sint.nat k := by unfold d; word
  let xl := slice.slice x w64 (W64 0) k
  let xh := slice.slice x w64 k x.len
  let yl := slice.slice y w64 (W64 0) k
  let yh := slice.slice y w64 k y.len
  let ty := slice.slice z w64 k d
  let zl := slice.slice z w64 (W64 0) d
  let zh := slice.slice z w64 d z.len
  let tx := slice.slice z w64 (W64 0) k
  have cut := ownSlice_split_all (GF := GF) k x dx xs hk
  have cutY := ownSlice_split_all (GF := GF) k y dy ys (by word)
  icases cutY.1 $$ Hy with ⟨Hyl,Hyh⟩
  icases cut.1 $$ Hx with ⟨Hxl,Hxh⟩
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply norm xl _ _ $$ Hxl as %a ⟨Hxl,%ha⟩
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply norm xh _ _ $$ Hxh as %c ⟨Hxh,%hc⟩
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply norm yl _ _ $$ Hyl as %a' ⟨Hyl,%ha'⟩
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply norm yh _ _ $$ Hyh as %c' ⟨Hyh,%hc'⟩
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply wp_save_after save p b $$ Hp as Hp
  irename «$r0» => Hz2
  irename «$r0» => Hz0
  irename «$r0» => Hy0
  irename «$r1» => Hy1
  irename «$r0» => Hx0
  irename «$r1» => Hx1
  ihave Hy := cutY.2 $$ [$Hyl $Hyh]
  ihave Hx := cut.2 $$ [$Hxl $Hxh]
  wp_apply wp_push_after push p b _ (d + W64 1) (by word) (by word) (frame.borrow zs)
    $$ [$Hp $HF $Hz $Hx $Hy] as %t ⟨%ts, %sb, Ht, %ht, Htop, He, HF, Hz, Hx, Hy⟩
  ihave %lt := ownSlice_len $$ Ht
  ihave %wt := ownSlice_wf $$ Ht
  have ht' : t.cap = t.len := ht.2.trans ht.1.symm
  ihave %atZ := frame.fresh t ts zs ht' $$ [$Ht $HF $Hz $Hx $Hy]
  ihave Hp : (stackAfter p sb : IProp GF) $$ [Htop]
  · unfold stackAfter; ileft; iframe
  have pk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len := by word
  have ca : HalfPrefix (GF := GF) (hG := hG) xl a (xs.take (sint.nat k)) :=
    ⟨ha.1,⟨ha.2.1,ha.2.2.1⟩,ha.2.2.2.1,ha.2.2.2.2⟩
  have cc : HalfPrefix (GF := GF) (hG := hG) xh c (xs.drop (sint.nat k)) :=
    ⟨hc.1,⟨hc.2.1,hc.2.2.1⟩,hc.2.2.2.1,hc.2.2.2.2⟩
  icases cut.1 $$ Hx with ⟨Hxl,Hxh⟩
  have ca' : HalfPrefix (GF := GF) (hG := hG) yl a' (ys.take (sint.nat k)) :=
    ⟨ha'.1,⟨ha'.2.1,ha'.2.2.1⟩,ha'.2.2.2.1,ha'.2.2.2.2⟩
  have cc' : HalfPrefix (GF := GF) (hG := hG) yh c' (ys.drop (sint.nat k)) :=
    ⟨hc'.1,⟨hc'.2.1,hc'.2.2.1⟩,hc'.2.2.2.1,hc'.2.2.2.2⟩
  icases cutY.1 $$ Hy with ⟨Hyl,Hyh⟩
  have cutZ := ownSlice_slice (GF := GF) k d z (DFrac.own 1) zs (by word)
  icases cutZ.1 $$ Hz with ⟨Htx,Hty,Htail⟩
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  irename «$r0» => Htyh
  irename «$r0» => Htxh
  irename «$r0» => Hz1
  wp_apply wp_sub_halves cmp make vec wordSub norm _ _ _ tx xl xh a c
    (zs.take (sint.nat k)) _ _ dx dx (by simp only [List.length_take]; omega)
    (by simp only [List.length_take,List.length_drop]; omega) ca cc
    $$ [$Htxh $Hx0 $Hx1 $Htx $Hxl $Hxh] as ⟨%r, %rs, %sr, Htxh, Hx0, Hx1, Htx, Hxl, Hxh, %hr⟩
  wp_apply wp_sub_halves cmp make vec wordSub norm _ _ _ ty yh yl c' a'
    (subslice (sint.nat k) (sint.nat d) zs) _ _ dy dy
    (by simp only [subslice,List.length_take,List.length_drop]; omega)
    (by simp only [subslice,List.length_take,List.length_drop]; omega) cc' ca'
    $$ [$Htyh $Hy1 $Hy0 $Hty $Hyh $Hyl] as ⟨%s, %ss, %sy, Htyh, Hy1, Hy0, Hty, Hyh, Hyl, %hs⟩
  ihave Hx := cut.2 $$ [$Hxl $Hxh]
  ihave Hy := cutY.2 $$ [$Hyl $Hyh]
  ihave %lr := ownSlice_len $$ Htx
  ihave %ls := ownSlice_len $$ Hty
  have lr' : rs.length = sint.nat k := by rw [lr.1, (slice_prefix_len _ _).1]
  have ls' : ss.length = sint.nat k := by
    rw [ls.1]; change sint.nat (d-k) = sint.nat k; word
  have atX := apart_slice t z (W64 0) k (by word) atZ.2.2
  have atY := apart_slice t z k d (by word) atZ.2.2
  have fr := (frame.prefix_output d (zs.drop (sint.nat d)) hd).differences sb t k rs ss ht'
    (by rw [(slice_prefix_len _ _).1]; word) lr'
  rw [(slice_prefix_len _ _).1,slice_slice_zero _ _ _ _ (by word),
    slice_slice_zero _ _ _ _ (by word)] at fr
  wp_apply wp_mul_halves mul p sb _ _ _ _ t tx ty r s sr sy ts rs ss _ _ atX atY
    (by word) (by omega) hr.1 hr.2.1 hs.1 hs.2.1 fr
    $$ [$Hp $Hz1 $Htxh $Htyh $He $HF $Htail $Hx $Hy $Ht $Htx $Hty]
    as ⟨%m, %ms, %sm, Hp, Hz1, ⟨He, ⟨HF,Htail⟩, Hx, Hy⟩, Ht, Htx, Hty, %hm⟩
  have ck := ownSlice_split_all (GF := GF) k zl (DFrac.own 1) (rs ++ ss)
    (by rw [(slice_prefix_len _ _).1]; word)
  unfold zl at ck
  rw [(slice_prefix_len _ _).1,slice_slice_zero _ _ _ _ (by word),
    slice_slice_zero _ _ _ _ (by word),List.take_left' lr',List.drop_left' lr'] at ck
  ihave Hzl := ck.2 $$ [$Htx $Hty]
  ihave Hz := combine_words z d (rs ++ ss) _ (by rw [List.length_append]; omega) hd $$ [$Hzl $Htail]
  wp_apply wp_slice_clear $$ Hz as Hz
  have linit : ((rs ++ ss) ++ zs.drop (sint.nat d)).length = zs.length := by
    rw [List.length_append,List.length_append,List.length_drop]; omega
  rw [linit, show zero_val w64 = W64 0 from rfl]
  let init := List.replicate zs.length (W64 0)
  let left := init.take (sint.nat d)
  let right := init.drop (sint.nat d)
  have ll : left.length = sint.nat d := by
    simp only [left,init,List.length_take,List.length_replicate]; omega
  have lh : right.length = zs.length - sint.nat d := by
    simp only [right,init,List.length_drop,List.length_replicate]
  icases (ownSlice_split_all d z _ init hd).1 $$ Hz with ⟨Hzl,Hzh⟩
  have clo := ownSlice_slice (GF := GF) (W64 0) k x dx xs (by word)
  have cloY := ownSlice_slice (GF := GF) (W64 0) k y dy ys (by word)
  have fl := ((frame.keep_middle sb t ms).prefix_output d right hd).slice_left (W64 0) k (by word)
  have fl' := (fl.swap.slice_left (W64 0) k (by word)).swap
  simp only [subslice,show sint.nat (W64 0) = 0 from rfl,List.drop_zero] at clo cloY fl'
  icases clo.1 $$ Hx with ⟨Hpre,Hxl,Hxh⟩
  icases cloY.1 $$ Hy with ⟨HpreY,Hyl,Hyh⟩
  have al := apart_slice zl x (W64 0) k (by word)
    (apart_slice x z (W64 0) d (by word) apartZX.symm).symm
  have al' := apart_slice zl y (W64 0) k (by word)
    (apart_slice y z (W64 0) d (by word) apartZY.symm).symm
  wp_apply wp_mul_halves mul p sb _ _ _ _ zl xl yl a a' false false left
    (xs.take (sint.nat k)) (ys.take (sint.nat k)) dx dy al al'
    (by simp only [List.length_take]; omega) (by simp only [List.length_take]; omega)
    ca.eq ca.bounds ca'.eq ca'.bounds fl'
    $$ [$Hp $Hz0 $Hx0 $Hy0 $He $HF $Ht $Hzh $Hpre $Hxh $HpreY $Hyh $Hzl $Hxl $Hyl]
    as ⟨%l,%lo,%sl,Hp,Hz0,⟨⟨⟨⟨He,HF,Ht⟩,Hzh⟩,Hpre,Hxh⟩,HpreY,Hyh⟩,Hzl,Hxl,Hyl,%rl⟩
  ihave Hx := clo.2 $$ [$Hpre $Hxl $Hxh]
  ihave Hy := cloY.2 $$ [$HpreY $Hyl $Hyh]
  ihave %llo := ownSlice_len $$ Hzl
  have lenlo : lo.length = sint.nat d := by rw [llo.1,(slice_prefix_len _ _).1]
  have chi := ownSlice_slice (GF := GF) k x.len x dx xs (by word)
  have chiY := ownSlice_slice (GF := GF) k y.len y dy ys (by word)
  have fh := ((frame.keep_middle sb t ms).suffix_output d lo hd lenlo).slice_left k x.len (by word)
  have fh' := (fh.swap.slice_left k y.len (by word)).swap
  simp only [subslice,← lx.1,← ly.1,List.take_length] at chi chiY fh'
  icases chi.1 $$ Hx with ⟨Hxl,Hxh,Hpost⟩
  icases chiY.1 $$ Hy with ⟨Hyl,Hyh,HpostY⟩
  have ah := apart_slice zh x k x.len (by word)
    (apart_slice x z d z.len (by word) apartZX.symm).symm
  have ah' := apart_slice zh y k y.len (by word)
    (apart_slice y z d z.len (by word) apartZY.symm).symm
  wp_apply wp_mul_halves mul p sb _ _ _ _ zh xh yh c c' false false right
    (xs.drop (sint.nat k)) (ys.drop (sint.nat k)) dx dy ah ah'
    (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
    cc.eq cc.bounds cc'.eq cc'.bounds fh'
    $$ [$Hp $Hz2 $Hx1 $Hy1 $He $HF $Ht $Hzl $Hxl $Hpost $Hyl $HpostY $Hzh $Hxh $Hyh]
    as ⟨%h,%hi,%sh,Hp,Hz2,⟨⟨⟨⟨He,HF,Ht⟩,Hzl⟩,Hxl,Hpost⟩,Hyl,HpostY⟩,Hzh,Hxh,Hyh,%rh⟩
  ihave Hx := chi.2 $$ [$Hxl $Hxh $Hpost]
  ihave Hy := chiY.2 $$ [$Hyl $Hyh $HpostY]
  have hlo := rl.1
  have hhi := rh.1
  rw [rl.2.1 rfl rfl,rh.2.1 rfl rfl]
  have low := hlo.cleared (by unfold left init; rw [List.take_replicate]; exact natValue_pad [] _)
  have high := hhi.cleared (by unfold right init; rw [List.drop_replicate]; exact natValue_pad [] _)
  have vlo := hlo.result.trans low.symm
  have vhi := hhi.result.trans high.symm
  rw [ca.value,ca'.value] at low
  rw [cc.value,cc'.value] at high
  have vm := hm.2.2
  rw [hr.2.2,hs.2.2] at vm
  rename_i Z0 Z2 Z1 Tx
  ihave Hmid := middle.start t m Z1 ms sm _ ht' hm.1.prefix_eq hm.1.bounds
    hm.1.normal vm $$ [$Hz1 $Ht]
  wp_apply wp_add_outer cmp add sub Z1 Z0 t zl l lo _ wt hlo.prefix_eq hlo.bounds hlo.normal vlo
    $$ [$Hmid $Hz0 $Hzl] as ⟨Hmid,Hzl⟩
  wp_apply wp_add_outer cmp add sub Z1 Z2 t zh h hi _ wt hhi.prefix_eq hhi.bounds hhi.normal vhi
    $$ [$Hmid $Hz2 $Hzh] as ⟨Hmid,Hzh⟩
  have pos := cross_nonneg xs ys (sint.nat k) _ _ low high
  icases middle.read t Z1 _ pos $$ Hmid with ⟨%q,%qs,%sq,Hz1,Hq,Hqc,Hback,%hq⟩
  ihave Hz := combine_words z d lo hi lenlo hd $$ [$Hzl $Hzh]
  ihave %len := ownSlice_len $$ Hz
  rw [List.length_append] at len
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply wp_join_product join z t q xs ys lo hi qs k wt (by word) (by omega) (by omega)
    low high hq.1 hq.2 $$ [$Hz $Hq $Hqc $Hback] as ⟨%out,%buf,Hz,Ht,%hv⟩
  ihave Hrel := release_extension b sb t buf $$ [$He $Ht]
  wp_apply wp_release restore p b sb $$ [$Hp $Hrel] as Hp
  iapply HΦ
  iexists out
  iframe
  ipureintro; exact hv

end Perennial.math.big
