/- Recursive step for Go's Karatsuba squaring algorithm. -/
module

public import Perennial.Proof.math.big.HalfDifference
public import Perennial.Proof.math.big.HalfSquare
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
theorem wp_karatsubaSqr_step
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
    (N : Nat) (square : fixedSquare (GF := GF) (hG := hG) N) :
    equalSquare (GF := GF) (hG := hG) (N+1) :=
    fun p b F z x zs xs dx hl hn h80 apartZX frame => by
  wp_start as ⟨Hp, HF, Hz, Hx⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %lz := ownSlice_len $$ Hz
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wz := ownSlice_wf $$ Hz
  icases big_of_init $$ Hpkg with ⟨-, -, -, -, #Hkar, -⟩
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_true (show z.len = W64 2 * x.len by word)]
  wp_auto
  rw [decide_eq_false (show ¬sint.Z x.len < sint.Z (W64 80) by word)]
  wp_auto
  rw [decide_eq_false (show ¬sint.Z x.len < sint.Z (W64 2) by word)]
  wp_auto
  let k := (x.len + W64 1).sdiv (W64 2)
  let d := W64 2 * k
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.len := by unfold k; word
  have kd : sint.nat k = (xs.length + 1) / 2 := by unfold k; word
  have hd : 0 ≤ sint.Z d ∧ sint.Z d ≤ sint.Z z.len := by unfold d; word
  have ld : sint.nat d = 2 * sint.nat k := by unfold d; word
  let xl := slice.slice x w64 (W64 0) k
  let xh := slice.slice x w64 k x.len
  let zl := slice.slice z w64 (W64 0) d
  let zh := slice.slice z w64 d z.len
  let tx := slice.slice z w64 (W64 0) k
  have cut := ownSlice_split_all (GF := GF) k x dx xs hk
  icases cut.1 $$ Hx with ⟨Hxl,Hxh⟩
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply norm xl _ _ $$ Hxl as %a ⟨Hxl,%ha⟩
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply norm xh _ _ $$ Hxh as %c ⟨Hxh,%hc⟩
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply wp_save_after save p b $$ Hp as Hp
  irename «$r0» => Hz2
  irename «$r0» => Hz0
  irename «$r0» => Hx0
  irename «$r1» => Hx1
  ihave Hx := cut.2 $$ [$Hxl $Hxh]
  wp_apply wp_push_after push p b _ (d + W64 1) (by word) (by word) (frame.borrow zs)
    $$ [$Hp $HF $Hz $Hx] as %t ⟨%ts, %sb, Ht, %ht, Htop, He, HF, Hz, Hx⟩
  ihave %lt := ownSlice_len $$ Ht
  ihave %wt := ownSlice_wf $$ Ht
  have ht' : t.cap = t.len := ht.2.trans ht.1.symm
  ihave %atZ := frame.fresh t ts zs ht' $$ [$Ht $HF $Hz $Hx]
  ihave Hp : (stackAfter p sb : IProp GF) $$ [Htop]
  · unfold stackAfter; ileft; iframe
  have pk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len := by word
  have ca : HalfPrefix (GF := GF) (hG := hG) xl a (xs.take (sint.nat k)) :=
    ⟨ha.1,⟨ha.2.1,ha.2.2.1⟩,ha.2.2.2.1,ha.2.2.2.2⟩
  have cc : HalfPrefix (GF := GF) (hG := hG) xh c (xs.drop (sint.nat k)) :=
    ⟨hc.1,⟨hc.2.1,hc.2.2.1⟩,hc.2.2.2.1,hc.2.2.2.2⟩
  icases cut.1 $$ Hx with ⟨Hxl,Hxh⟩
  icases (ownSlice_split_all k z _ zs pk).1 $$ Hz with ⟨Htx,Htail⟩
  rw [ite_eq_left (by word)]
  wp_auto
  irename «$r0» => Htxh
  irename «$r0» => Hz1
  wp_apply wp_sub_halves cmp make vec wordSub norm _ _ _ tx xl xh a c
    (zs.take (sint.nat k)) _ _ dx dx (by simp only [List.length_take]; omega)
    (by simp only [List.length_take,List.length_drop]; omega) ca cc
    $$ [$Htxh $Hx0 $Hx1 $Htx $Hxl $Hxh] as ⟨%r, %rs, %sr, Htxh, Hx0, Hx1, Htx, Hxl, Hxh, %hr⟩
  ihave Hx := cut.2 $$ [$Hxl $Hxh]
  ihave %lr := ownSlice_len $$ Htx
  have lr' : rs.length = sint.nat k := by rw [lr.1, (slice_prefix_len _ _).1]
  have atX := apart_slice t z (W64 0) k (by word) atZ
  have fr := (frame.prefix_output k (zs.drop (sint.nat k)) pk).difference sb t rs ht'
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply wp_square_half square p sb _ t tx r ts rs _ atX (by word) (by omega)
    hr.1 hr.2.1 fr $$ [$Hp $He $HF $Htail $Hx $Ht $Htx]
    as %m ⟨%ms, Hp, ⟨He, ⟨HF,Htail⟩, Hx⟩, Ht, Htx, %hm⟩
  ihave Hz := combine_words z k _ _ lr' pk $$ [$Htx $Htail]
  wp_apply wp_slice_clear $$ Hz as Hz
  have linit : (rs ++ zs.drop (sint.nat k)).length = zs.length := by
    rw [List.length_append,List.length_drop]; omega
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
  have fl := ((frame.keep_middle sb t ms).prefix_output d right hd).slice_input (W64 0) k (by word)
  simp only [subslice,show sint.nat (W64 0) = 0 from rfl,List.drop_zero] at clo fl
  icases clo.1 $$ Hx with ⟨Hpre,Hxl,Hxh⟩
  have al := apart_slice zl x (W64 0) k (by word)
    (apart_slice x z (W64 0) d (by word) apartZX.symm).symm
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply wp_square_half square p sb _ zl xl a left (xs.take (sint.nat k)) dx al
    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) ca.eq ca.bounds fl
    $$ [$Hp $He $HF $Ht $Hzh $Hpre $Hxh $Hzl $Hxl]
    as %l ⟨%lo, Hp, ⟨⟨⟨He,HF,Ht⟩,Hzh⟩,Hpre,Hxh⟩, Hzl, Hxl, %hlo⟩
  ihave Hx := clo.2 $$ [$Hpre $Hxl $Hxh]
  ihave %llo := ownSlice_len $$ Hzl
  have lenlo : lo.length = sint.nat d := by rw [llo.1,(slice_prefix_len _ _).1]
  have chi := ownSlice_slice (GF := GF) k x.len x dx xs (by word)
  have fh := ((frame.keep_middle sb t ms).suffix_output d lo hd lenlo).slice_input k x.len (by word)
  simp only [subslice,← lx.1,List.take_length] at chi fh
  icases chi.1 $$ Hx with ⟨Hxl,Hxh,Hpost⟩
  have ah := apart_slice zh x k x.len (by word)
    (apart_slice x z d z.len (by word) apartZX.symm).symm
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply wp_square_half square p sb _ zh xh c right (xs.drop (sint.nat k)) dx ah
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) cc.eq cc.bounds fh
    $$ [$Hp $He $HF $Ht $Hzl $Hxl $Hpost $Hzh $Hxh]
    as %h ⟨%hi, Hp, ⟨⟨⟨He,HF,Ht⟩,Hzl⟩,Hxl,Hpost⟩, Hzh, Hxh, %hhi⟩
  ihave Hx := chi.2 $$ [$Hxl $Hxh $Hpost]
  have low := hlo.cleared (by unfold left init; rw [List.take_replicate]; exact natValue_pad [] _)
  have high := hhi.cleared (by unfold right init; rw [List.drop_replicate]; exact natValue_pad [] _)
  have vlo := hlo.result.trans low.symm
  have vhi := hhi.result.trans high.symm
  rw [ca.value] at low
  rw [cc.value] at high
  let delta := natValue (xs.take (sint.nat k)) - natValue (xs.drop (sint.nat k))
  have vm : -natValue (ms.take (sint.nat m.len)) = delta * (-delta) := by
    rw [hm.result]
    unfold delta
    rw [← hr.2.2]
    cases sr <;> simp [Int.mul_neg,Int.neg_mul]
  rename_i X0 Z0 Z2 Z1
  ihave Hmid := middle.start t m Z1 ms true (delta * (-delta)) ht' hm.prefix_eq hm.bounds
    hm.normal vm $$ [$Hz1 $Ht]
  wp_apply wp_add_outer cmp add sub Z1 Z0 t zl l lo _ wt hlo.prefix_eq hlo.bounds hlo.normal vlo
    $$ [$Hmid $Hz0 $Hzl] as ⟨Hmid,Hzl⟩
  wp_apply wp_add_outer cmp add sub Z1 Z2 t zh h hi _ wt hhi.prefix_eq hhi.bounds hhi.normal vhi
    $$ [$Hmid $Hz2 $Hzh] as ⟨Hmid,Hzh⟩
  have pos := cross_nonneg xs xs (sint.nat k) _ _ low high
  have neg : -delta = natValue (xs.drop (sint.nat k)) - natValue (xs.take (sint.nat k)) := by
    unfold delta; omega
  rw [neg]
  icases middle.read t Z1 _ pos $$ Hmid with ⟨%q,%qs,%sq,Hz1,Hq,Hqc,Hback,%hq⟩
  ihave Hz := combine_words z d lo hi lenlo hd $$ [$Hzl $Hzh]
  ihave %len := ownSlice_len $$ Hz
  rw [List.length_append] at len
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply wp_join_product join z t q xs xs lo hi qs k wt (by word) (by omega) (by omega)
    low high hq.1 hq.2 $$ [$Hz $Hq $Hqc $Hback] as ⟨%out,%buf,Hz,Ht,%hv⟩
  ihave Hrel := release_extension b sb t buf $$ [$He $Ht]
  wp_apply wp_release restore p b sb $$ [$Hp $Hrel] as Hp
  iapply HΦ
  iexists out
  iframe
  ipureintro; exact hv

end Perennial.math.big
