/-
The two correction loops in divRecursiveStep share the update. The main
loop breaks as soon as the estimate fits. The final loop tests it twice.
-/
module

public import Perennial.Proof.math.big.ProductCorrection

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def correctionLoop [GooseExts] [GoGlobalContext] (last : Bool)
    (i_ptr u_ptr v_ptr qhat_ptr qhatv_ptr s_ptr : Loc) : Expr :=
  let adjust : Expr :=
    do:
        (let: "$a0" := ![nat.ty] #qhat_ptr in
          let: "$a1" := ![nat.ty] #qhat_ptr in
            let: "$a2" := #(W64 1) in ((((FuncResolve subVW []) #()) "$a0") "$a1") "$a2") ;;;
      let: "$r0" :=
        let: "$a0" :=
          let: "$s" := ![nat.ty] #qhatv_ptr in
            (Slice nat.ty) (("$s", #(W64 0)), ![go.int] #s_ptr) in
          let: "$a1" :=
            let: "$s" := ![nat.ty] #qhatv_ptr in
              (Slice nat.ty) (("$s", #(W64 0)), ![go.int] #s_ptr) in
            let: "$a2" :=
              let: "$s" := ![nat.ty] #v_ptr in (Slice nat.ty) (("$s", #(W64 0)), ![go.int] #s_ptr) in
              ((((FuncResolve subVV []) #()) "$a0") "$a1") "$a2" in
        let: "c" := (GoAlloc Word.ty) ((GoZeroVal Word.ty) #()) in
          do: "c" <-[Word.ty] "$r0" ;;;
            (if:
                (Convert go.untypedBool go.bool)
                  ((let: "$a0" := ![nat.ty] #qhatv_ptr in
                      ((FuncResolve go.len [nat.ty]) #()) "$a0") >⟨go.int⟩
                    ![go.int] #s_ptr) then
                do:
                  (let: "$a0" :=
                    let: "$s" := ![nat.ty] #qhatv_ptr in
                      (Slice nat.ty)
                        (("$s", ![go.int] #s_ptr), ((FuncResolve go.len [nat.ty]) #()) "$s") in
                    let: "$a1" :=
                      let: "$s" := ![nat.ty] #qhatv_ptr in
                        (Slice nat.ty)
                          (("$s", ![go.int] #s_ptr), ((FuncResolve go.len [nat.ty]) #()) "$s") in
                      let: "$a2" := ![Word.ty] "c" in
                        ((((FuncResolve subVW []) #()) "$a0") "$a1") "$a2") else
                do: #()) ;;;
              do:
                (let: "$a0" :=
                  let: "$s" := ![nat.ty] #u_ptr in
                    (Slice nat.ty)
                      (("$s", ![go.int] #s_ptr), ((FuncResolve go.len [nat.ty]) #()) "$s") in
                  let: "$a1" :=
                    let: "$s" := ![nat.ty] #v_ptr in
                      (Slice nat.ty)
                        (("$s", ![go.int] #s_ptr), ((FuncResolve go.len [nat.ty]) #()) "$s") in
                    (((FuncResolve addTo []) #()) "$a0") "$a1")
  let test : Expr := if last then
      (if: (Convert go.untypedBool go.bool) (![go.int] "e" >⟨go.int⟩ #(W64 0)) then adjust else do: #())
    else
      ((if: (Convert go.untypedBool go.bool) (![go.int] "e" ≤⟨go.int⟩ #(W64 0)) then doBreak #() else
        do: #()) ;;; adjust)
  App (App (App (Val doFor)
    (Val glv(λ: <>, ![go.int] #i_ptr <⟨go.int⟩ #(W64 2))))
    (Val glv(λ: <>,
      let: "$r0" :=
        let: "$a0" := ((MethodResolve nat.ty.PointerType go!"norm") #u_ptr) #() in
          ((MethodResolve nat.ty.PointerType go!"cmp") #qhatv_ptr) "$a0" in
        let: "e" := (GoAlloc go.int) ((GoZeroVal go.int) #()) in
          do: "e" <-[go.int] "$r0" ;;; test)))
    (Val glv(λ: <>, do: #i_ptr <-[go.int] ![go.int] #i_ptr +⟨go.int⟩ #(W64 1)))


variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 2000000 in
theorem wp_correctionLoop
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_subVW : subVW.spec (GF := GF) (hG := hG))
    (wp_subVV : subVV.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (last : Bool) (i_ptr u_ptr v_ptr qhat_ptr qhatv_ptr s_ptr : Loc)
    (u v q z r : GoSlice) (us vs qs ps : List w64) (dq : DFrac)
    (k : w64) (U P : Int)
    (hv : scaledDivisor vs) (hk : 0 ≤ sint.Z k ∧ sint.nat k + 2 ≤ vs.length)
    (hw : sint.Z k ≤ sint.Z u.len) (hb : U < radix us.length)
    (hp : PaddedProduct (GF := GF) (hG := hG) z r ps P)
    (hc : sint.Z k ≤ sint.Z z.len)
    (st : Correction U (radix (sint.nat k) * natValue (vs.drop (sint.nat k)))
        (natValue (vs.take (sint.nat k))) 0 qs (ps.take (sint.nat r.len)) us) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.math.big -∗
      i_ptr ↦ W64 0 -∗ u_ptr ↦ u -∗ v_ptr ↦ v -∗ qhat_ptr ↦ q -∗ qhatv_ptr ↦ r -∗ s_ptr ↦ k -∗
      u ↦* us -∗ v ↦*{dq} vs -∗ q ↦* qs -∗ z ↦* ps -∗
      WP (correctionLoop last i_ptr u_ptr v_ptr qhat_ptr qhatv_ptr s_ptr)
      {{ fun ret => iprop(⌜ret = executeVal⌝ ∗ u_ptr ↦ u ∗ v_ptr ↦ v ∗ qhat_ptr ↦ q ∗ qhatv_ptr ↦ r ∗
        v ↦*{dq} vs ∗ ∃ (ds prod rem tail : List w64),
          q ↦* ds ∗ r ↦* prod ∗ u ↦* rem ∗ slice.slice z w64 r.len z.len ↦* tail ∗
          ⌜Correction U (radix (sint.nat k) * natValue (vs.drop (sint.nat k)))
             (natValue (vs.take (sint.nat k))) 1 ds prod rem ∧ natValue prod ≤ natValue rem⌝) }} := by
  iintro #Hpkg i u v qhat qhatv s Hu Hv Hq Hz
  ihave %lu := ownSlice_len $$ Hu
  ihave %lv := ownSlice_len $$ Hv
  ihave %wv := ownSlice_wf $$ Hv
  ihave %wz := ownSlice_wf $$ Hz
  ihave %lz := ownSlice_len $$ Hz
  have he := hp.prefix_eq
  have hr := hp.bounds
  have hrc : r.cap = z.cap := by rw [he, (slice_prefix_len _ _).2]
  have cut := ownSlice_split_all (GF := GF) r.len z (DFrac.own 1) ps hr
  rw [← he] at cut
  icases cut.1 $$ Hz with ⟨Hp, Htail⟩
  let D := radix (sint.nat k) * natValue (vs.drop (sint.nat k))
  let L := natValue (vs.take (sint.nat k))
  ihave HI : (∃ (j : w64) (ds prod rem tail : List w64),
      "i" ∷ i_ptr ↦ j ∗ "Hq" ∷ q ↦* ds ∗ "Hp" ∷ r ↦* prod ∗ "Hu" ∷ u ↦* rem ∗
      "Htail" ∷ slice.slice z w64 r.len z.len ↦* tail ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 2 ∧ Correction U D L (sint.nat j) ds prod rem ∧
        (sint.nat j = 0 → prod = ps.take (sint.nat r.len) ∧ tail = ps.drop (sint.nat r.len))⌝ :
      IProp GF) $$ [i Hq Hp Hu Htail]
  · iexists W64 0, qs, _, us, _
    iframe
    ipureintro
    exact ⟨by decide, by decide, st, fun _ => ⟨rfl, rfl⟩⟩
  unfold correctionLoop
  wp_for HI
  wp_if_destruct

  rotate_left
  · have ready := Hj.2.2.1.ready (by word)
    have hd := Hj.2.2.1
    isplit; · ipureintro; trivial
    iframe
    ipureintro
    exact ⟨⟨hd.product, hd.compare, hd.division, hd.bound, fun h => by omega⟩, ready⟩
  have hj := Hif
  have hd := Hj.2.2.1
  wp_method_call
  wp_auto
  wp_apply wp_norm u rem _ $$ Hu as %a ⟨Hu, %ha⟩
  wp_method_call
  wp_auto
  wp_apply wp_cmp_window wp_cmp r u a prod rem hd.compare ha $$ [$Hp $Hu] as ⟨Hp, Hu⟩
  by_cases hle : natValue prod ≤ natValue rem
  · have hcmp : ¬sint.Z (W64 0) < sint.Z (W64 (natValue prod - natValue rem).sign) := by
      rw [positive_cmp]; omega
    cases last
    · rw [ite_eq_right (by decide)]
      wp_auto
      rw [decide_eq_true (show sint.Z (W64 (natValue prod - natValue rem).sign) ≤ sint.Z (W64 0) by omega)]
      wp_auto
      wp_for_post
      iframe
      ipureintro
      exact ⟨rfl, ⟨hd.product, hd.compare, hd.division, hd.bound, fun h => by omega⟩, hle⟩
    rw [ite_eq_left rfl]
    wp_auto
    rw [decide_eq_false hcmp]
    wp_auto
    wp_for_post
    iframe
    iexists j + W64 1, ds, prod, rem, tail
    iframe
    ipureintro
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
    exact ⟨by word, by word, hd.keep hle, by omega⟩
  have hlt : natValue rem < natValue prod := by omega
  have hcmp := (positive_cmp _ _).2 hlt
  cases last
  case' false =>
    rw [ite_eq_right (by decide)]
    wp_auto
    rw [decide_eq_false (show ¬ sint.Z (W64 (natValue prod - natValue rem).sign) ≤ sint.Z (W64 0) by omega)]
    wp_auto
  case' true =>
    rw [ite_eq_left rfl]
    wp_auto
    rw [decide_eq_true hcmp]
    wp_auto

  all_goals
    obtain ⟨hpos, hlo, hroom⟩ := hd.permits hlt
    have h0 := (hd.excess hlt).1
    obtain ⟨hp0, ht0⟩ := Hj.2.2.2 h0
    have val : natValue prod = P := hp0 ▸ hp.result
    wp_apply wp_sub_word wp_subVW q ds (W64 1) (by change 1 ≤ natValue ds; omega) $$ [$Hq]
      as ⟨%ds', Hq, %hd'⟩
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    ihave Hz : (z ↦* ps : IProp GF) $$ [Hp Htail]
    · rw [hp0, ht0]
      iapply cut.2; iframe
    have hkv : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z v.len := by word
    have split := ownSlice_split_all (GF := GF) k v dq vs hkv
    icases split.1 $$ Hv with ⟨Hvl, Hvh⟩
    wp_apply wp_sub_product_low wp_subVV z r (slice.slice v w64 (W64 0) k)
      ps (vs.take (sint.nat k)) dq k P hp (slice_prefix_len _ _).1 hc (by rw [← val]; exact hlo)
      $$ [$Hz $Hvl] as %c ⟨%tmp, %rest, Hp, Htail, Hvl, %hc'⟩
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ qhatv_ptr ↦ r ∗
        s_ptr ↦ k ∗ ∃ prod' : List w64, r ↦* prod' ∗ ⌜natValue prod' = P-L⌝)))
      $$ [qhatv s c Hp]
    · wp_if_destruct
      · rw [ite_eq_left (by word)]
        wp_auto
        rw [ite_eq_left (by word)]
        wp_auto
        wp_apply wp_sub_suffix wp_subVW r tmp k c _ (by word) hc'.1 $$ [$Hp] as ⟨%prod', Hp, %hval⟩
        iframe
        ipureintro; exact ⟨rfl, hval⟩
      iframe
      ipureintro
      have hvv : natValue tmp = P-L := hc'.1.finish (hc'.2 (by omega))
      simp [hvv]
    iintro %ret ⟨%hret, qhatv, s, %prod', Hp, %hval⟩
    subst ret
    wp_auto

    ihave %wu := ownSlice_wf $$ Hu
    ihave %lr := ownSlice_len $$ Hu
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    have hfit : natValue rem + D < radix rem.length := by
      rw [lr.1, ← lu.1]; omega
    wp_apply wp_addTo_shifted wp_addTo u _ rem _ k dq ⟨hk.1, hw⟩ (.inl (hv.drop _ hk.2).normal)
      hfit $$ [$Hu $Hvh] as ⟨%rem', Hu, Hvh, %hr'⟩
    ihave Hv := split.2 $$ [$Hvl $Hvh]
    ihave %lp := ownSlice_len $$ Hp
    have plen : prod'.length = prod.length := by
      rw [lp.1, hp0, List.length_take, Nat.min_eq_left (by word)]
    have hd'' := hd.decrement hlt ds' prod' rem' hd' plen (by rw [val]; exact hval) hr'
    wp_for_post
    iframe
    iexists j + W64 1, ds', prod', rem', rest
    iframe
    ipureintro
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
    exact ⟨by word, by word, hd'', by omega⟩

end Perennial.math.big
