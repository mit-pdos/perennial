/-
The proof of `reflect.Copy`.
-/
module

public import Perennial.Spec.reflect.Copy
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.Load
public import Perennial.Spec.internal.reflectcore.Store
public import Perennial.Spec.internal.reflectcore.Box
public import Perennial.Spec.internal.reflectcore.SliceLen
public import Perennial.Spec.internal.reflectcore.SliceIndex
public import Perennial.Spec.internal.reflectcore.MakeSliceAt
public import Perennial.Proof.internal.reflectlite.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem reflect.Copy.set_self {α : Type} (l : List α) (i : Nat) (x : α) (h : l[i]? = some x) :
    l.set i x = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

theorem reflect.Copy.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_Store : internal.reflectcore.Store.spec (GF := GF) (hG := hG))
    (wp_Box : internal.reflectcore.Box.spec (GF := GF) (hG := hG))
    (wp_SliceLen : internal.reflectcore.SliceLen.spec (GF := GF) (hG := hG))
    (wp_SliceIndex : internal.reflectcore.SliceIndex.spec (GF := GF) (hG := hG))
    (wp_MakeSliceAt : internal.reflectcore.MakeSliceAt.spec (GF := GF) (hG := hG)) :
    reflect.Copy.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ Sd Ss E uE _ _ _ _ _ _ _ vd vs qd qs dqd dqs dq sd ss xd xs htd hpd hkd hrod hts hps
    hks hros hEi hEn
  obtain ⟨td, pd, fd⟩ := vd
  obtain ⟨ts, ps, fs⟩ := vs
  simp only at htd hpd hkd hrod hts hps hks hros
  subst htd hpd hts hps
  have hUd : _root_.Perennial.underlying Sd = go.SliceType E := go.is_underlying
  have hUs : _root_.Perennial.underlying Ss = go.SliceType E := go.is_underlying
  wp_start as ⟨Hqd, Hqs, Hd, Hs⟩
  ihave %Hdl := ownSlice_len $$ Hd
  ihave %Hsl := ownSlice_len $$ Hs
  try wp_auto
  have hz : ∀ f : w64, f &&& W64 31 = W64 23 → f ≠ W64 0 := by
    rintro f h rfl
    exact absurd h (by decide)
  have hnd := hz fd hkd
  have hns := hz fs hks
  iterate 12 ((try wp_meth1); (try wp_apply wp_flag_kind); (try simp only [hkd, hrod, hnd, hks, hros, hns, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false]); (try wp_auto))
  have hed : go.typeQuery .elem Sd 0 = some #(go.tok E) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  have hes : go.typeQuery .elem Ss 0 = some #(go.tok E) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  unfold go.tok at hed hes ⊢
  wp_apply wp_TypeElem Sd null _ hed
  try wp_auto
  wp_meths
  try wp_auto
  wp_apply wp_TypeElem Ss null _ hes
  try wp_auto
  wp_meth1
  try wp_auto
  wp_meths
  try wp_auto
  wp_apply wp_TypeUnderlying Sd null
  rw [hUd]
  unfold go.tok
  wp_apply wp_PtrTok
  try unfold go.tok
  wp_apply wp_ConvertAt.1 (t := go.PointerType Sd) (u := go.PointerType (go.SliceType E)) qd qd null
    rfl rfl (go.convertExposed_pointer Sd) (go.convertExposed_pointer (go.SliceType E))
  try wp_auto
  wp_apply wp_Load.1 (T := go.SliceType E) (Tu := go.SliceType E) qd dqd sd rfl rfl $$ [$Hqd] as Hqd
  wp_apply wp_Box (T := go.SliceType E) (Tu := go.SliceType E) sd rfl as %bd Hbd
  try wp_auto
  wp_meth1
  try wp_auto
  wp_meths
  try wp_auto
  wp_apply wp_TypeUnderlying Ss null
  rw [hUs]
  unfold go.tok
  wp_apply wp_PtrTok
  try unfold go.tok
  wp_apply wp_ConvertAt.1 (t := go.PointerType Ss) (u := go.PointerType (go.SliceType E)) qs qs null
    rfl rfl (go.convertExposed_pointer Ss) (go.convertExposed_pointer (go.SliceType E))
  try wp_auto
  wp_apply wp_Load.1 (T := go.SliceType E) (Tu := go.SliceType E) qs dqs ss rfl rfl $$ [$Hqs] as Hqs
  wp_apply wp_Box (T := go.SliceType E) (Tu := go.SliceType E) ss rfl as %bs Hbs
  try wp_auto
  wp_apply wp_SliceLen E #null bd (DFrac.own 1) sd $$ [$Hbd] as Hbd
  try wp_auto
  wp_apply wp_SliceLen E #null bs (DFrac.own 1) ss $$ [$Hbs] as Hbs
  try wp_auto
  have hdn : sint.nat sd.len = (sint.Z sd.len).toNat := rfl
  have hsn : sint.nat ss.len = (sint.Z ss.len).toNat := rfl
  wp_if_destruct
  · try wp_auto
    generalize hnd : ss.len = nv
    have hnv : sint.Z nv = ((min xd.length xs.length : Nat) : Int) := by subst hnd; omega
    have hn0 : 0 ≤ sint.Z nv := by omega
    have hnle : sint.Z nv ≤ sint.Z nv := Int.le_refl _
    wp_apply wp_MakeSliceAt (V := V) (T := E) #null nv nv hn0 hnle as %tl ⟨Htl, Htlc, %htlc⟩
    wp_apply wp_Box (T := go.SliceType E) (Tu := go.SliceType E) tl rfl as %bt Hbt
    try wp_auto
    ihave %Htll := ownSlice_len $$ Htl
    simp only [List.length_replicate] at Htll
    have htl : sint.Z tl.len = sint.Z nv := by
      have : sint.nat tl.len = (sint.Z tl.len).toNat := rfl
      have : sint.nat nv = (sint.Z nv).toNat := rfl
      omega
    have hN : ((min xd.length xs.length : Nat) : Int) ≤ sint.Z sd.len ∧
        ((min xd.length xs.length : Nat) : Int) ≤ sint.Z ss.len := by omega
    ihave HI : iprop(∃ (iv : w64) (ys : List V), "i" ∷ i_ptr ↦ iv ∗ "Htl" ∷ tl ↦* ys ∗
        "%Hi1" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z nv ∧ ys.length = (sint.Z nv).toNat ∧
          ∀ k : Nat, k < (sint.Z iv).toNat → ys[k]? = xs[k]?⌝) $$ [i Htl]
    · iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, by simp, ?_⟩
      intro k hk
      simp at hk
    wp_for HI
    wp_if_destruct
    · have hiv : sint.Z iv < sint.Z nv := by
        first | simpa using Hif | (have h := go.intoVal_inj Hif; simpa using h)
      have hit : (sint.Z iv).toNat < ys.length := by omega
      have his : (sint.Z iv).toNat < xs.length := by omega
      obtain ⟨y, hy⟩ : ∃ y, ys[(sint.Z iv).toNat]? = some y := ⟨_, List.getElem?_eq_getElem hit⟩
      obtain ⟨x, hx⟩ : ∃ x, xs[(sint.Z iv).toNat]? = some x := ⟨_, List.getElem?_eq_getElem his⟩
      wp_apply wp_SliceIndex (V := V) #null bt (DFrac.own 1) tl iv Hi1.1 (by omega) $$ [$Hbt] as Hbt
      wp_apply wp_SliceIndex (V := V) #null bs (DFrac.own 1) ss iv Hi1.1 (by omega) $$ [$Hbs] as Hbs
      ihave ⟨He, Hback⟩ := ownSlice_elem_acc (sint.Z iv) x ss dq xs Hi1.1 hx $$ Hs
      wp_apply wp_Load.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) ss) dq x hEi hEn $$ [$He] as He
      ihave Hs := Hback $$ %x He
      rw [Copy.set_self xs _ x hx]
      ihave ⟨Ht, Htback⟩ := ownSlice_elem_acc (sint.Z iv) y tl (DFrac.own 1) ys Hi1.1 hy $$ Htl
      wp_apply wp_Store.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) tl) y x hEi $$ [$Ht] as Ht
      ihave Htl := Htback $$ %x Ht
      try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      have hi1 : sint.Z (iv + W64 1) = sint.Z iv + 1 := by word
      refine ⟨by omega, by omega, by simp [List.length_set]; omega, ?_⟩
      intro k hk
      rw [List.getElem?_set]
      by_cases hkk : (sint.Z iv).toNat = k
      · subst hkk; simp [hit, hx]
      · simp only [hkk, ite_false]; exact Hi1.2.2.2 k (by omega)
    · have hiv : sint.Z iv = sint.Z nv := by
        have : ¬ sint.Z iv < sint.Z nv := by
          first | simpa using Hif | (intro h; apply Hif; simp [h])
        omega
      have hys : ∀ k : Nat, k < (sint.Z nv).toNat → ys[k]? = xs[k]? := by
        intro k hk; exact Hi1.2.2.2 k (by omega)
      have hysl : ys.length = (sint.Z nv).toNat := Hi1.2.2.1
      ihave HI2 : iprop(∃ (iv : w64) (zs : List V), "i" ∷ i_ptr ↦ iv ∗ "Hd" ∷ sd ↦* zs ∗
          "%Hi2" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z nv ∧ zs.length = xd.length ∧
            (∀ k : Nat, k < (sint.Z iv).toNat → zs[k]? = xs[k]?) ∧
            (∀ k : Nat, (sint.Z iv).toNat ≤ k → zs[k]? = xd[k]?)⌝) $$ [i Hd]
      · iexists _, _
        iframe
        ipureintro
        refine ⟨by word, by word, rfl, ?_, ?_⟩
        · intro k hk; simp at hk
        · intro k _; rfl
      wp_for HI2
      wp_if_destruct
      · have hiv2 : sint.Z iv < sint.Z nv := by
          first | simpa using Hif | (have h := go.intoVal_inj Hif; simpa using h)
        have hzt : (sint.Z iv).toNat < zs.length := by omega
        have hyt : (sint.Z iv).toNat < ys.length := by omega
        obtain ⟨z, hz⟩ : ∃ z, zs[(sint.Z iv).toNat]? = some z := ⟨_, List.getElem?_eq_getElem hzt⟩
        obtain ⟨y, hy⟩ : ∃ y, ys[(sint.Z iv).toNat]? = some y := ⟨_, List.getElem?_eq_getElem hyt⟩
        wp_apply wp_SliceIndex (V := V) #null bd (DFrac.own 1) sd iv Hi2.1 (by omega) $$ [$Hbd] as Hbd
        wp_apply wp_SliceIndex (V := V) #null bt (DFrac.own 1) tl iv Hi2.1 (by omega) $$ [$Hbt] as Hbt
        ihave ⟨Ht, Htback⟩ := ownSlice_elem_acc (sint.Z iv) y tl (DFrac.own 1) ys Hi2.1 hy $$ Htl
        wp_apply wp_Load.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) tl) (DFrac.own 1) y hEi hEn $$ [$Ht] as Ht
        ihave Htl := Htback $$ %y Ht
        rw [Copy.set_self ys _ y hy]
        ihave ⟨He, Heback⟩ := ownSlice_elem_acc (sint.Z iv) z sd (DFrac.own 1) zs Hi2.1 hz $$ Hd
        wp_apply wp_Store.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) sd) z y hEi $$ [$He] as He
        ihave Hd := Heback $$ %y He
        try wp_auto
        wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro
        have hi1 : sint.Z (iv + W64 1) = sint.Z iv + 1 := by word
        have hxy : xs[(sint.Z iv).toNat]? = some y := by rw [← hys _ (by omega)]; exact hy
        refine ⟨by omega, by omega, by simp [List.length_set]; omega, ?_, ?_⟩
        · intro k hk
          rw [List.getElem?_set]
          by_cases hkk : (sint.Z iv).toNat = k
          · subst hkk; simp [hzt, hxy]
          · simp only [hkk, ite_false]; exact Hi2.2.2.2.1 k (by omega)
        · intro k hk
          rw [List.getElem?_set]
          have hkk : (sint.Z iv).toNat ≠ k := by omega
          simp only [hkk, ite_false]; exact Hi2.2.2.2.2 k (by omega)
      · have hiv2 : sint.Z iv = sint.Z nv := by
          have : ¬ sint.Z iv < sint.Z nv := by
            first | simpa using Hif | (intro h; apply Hif; simp [h])
          omega
        try wp_auto
        have hval : nv = W64 (min (xd.length : Int) (xs.length : Int)) := by
          have h1 : min (xd.length : Int) (xs.length : Int) = ((min xd.length xs.length : Nat) : Int) := by omega
          rw [h1, ← hnv]
          word
        have hlist : zs = List.take (min xd.length xs.length) xs ++ List.drop (min xd.length xs.length) xd := by
          apply List.ext_getElem?
          intro k
          by_cases hk : k < min xd.length xs.length
          · rw [Hi2.2.2.2.1 k (by omega)]
            rw [List.getElem?_append_left (by simp; omega)]
            simp [List.getElem?_take, hk]
          · rw [Hi2.2.2.2.2 k (by omega)]
            rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.getElem?_drop, List.length_take]
            congr 1
            omega
        rw [hval, hlist]
        iapply HΦ
        iframe
  · try wp_auto
    generalize hnd : sd.len = nv
    have hnv : sint.Z nv = ((min xd.length xs.length : Nat) : Int) := by subst hnd; omega
    have hn0 : 0 ≤ sint.Z nv := by omega
    have hnle : sint.Z nv ≤ sint.Z nv := Int.le_refl _
    wp_apply wp_MakeSliceAt (V := V) (T := E) #null nv nv hn0 hnle as %tl ⟨Htl, Htlc, %htlc⟩
    wp_apply wp_Box (T := go.SliceType E) (Tu := go.SliceType E) tl rfl as %bt Hbt
    try wp_auto
    ihave %Htll := ownSlice_len $$ Htl
    simp only [List.length_replicate] at Htll
    have htl : sint.Z tl.len = sint.Z nv := by
      have : sint.nat tl.len = (sint.Z tl.len).toNat := rfl
      have : sint.nat nv = (sint.Z nv).toNat := rfl
      omega
    have hN : ((min xd.length xs.length : Nat) : Int) ≤ sint.Z sd.len ∧
        ((min xd.length xs.length : Nat) : Int) ≤ sint.Z ss.len := by omega
    ihave HI : iprop(∃ (iv : w64) (ys : List V), "i" ∷ i_ptr ↦ iv ∗ "Htl" ∷ tl ↦* ys ∗
        "%Hi1" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z nv ∧ ys.length = (sint.Z nv).toNat ∧
          ∀ k : Nat, k < (sint.Z iv).toNat → ys[k]? = xs[k]?⌝) $$ [i Htl]
    · iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, by simp, ?_⟩
      intro k hk
      simp at hk
    wp_for HI
    wp_if_destruct
    · have hiv : sint.Z iv < sint.Z nv := by
        first | simpa using Hif | (have h := go.intoVal_inj Hif; simpa using h)
      have hit : (sint.Z iv).toNat < ys.length := by omega
      have his : (sint.Z iv).toNat < xs.length := by omega
      obtain ⟨y, hy⟩ : ∃ y, ys[(sint.Z iv).toNat]? = some y := ⟨_, List.getElem?_eq_getElem hit⟩
      obtain ⟨x, hx⟩ : ∃ x, xs[(sint.Z iv).toNat]? = some x := ⟨_, List.getElem?_eq_getElem his⟩
      wp_apply wp_SliceIndex (V := V) #null bt (DFrac.own 1) tl iv Hi1.1 (by omega) $$ [$Hbt] as Hbt
      wp_apply wp_SliceIndex (V := V) #null bs (DFrac.own 1) ss iv Hi1.1 (by omega) $$ [$Hbs] as Hbs
      ihave ⟨He, Hback⟩ := ownSlice_elem_acc (sint.Z iv) x ss dq xs Hi1.1 hx $$ Hs
      wp_apply wp_Load.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) ss) dq x hEi hEn $$ [$He] as He
      ihave Hs := Hback $$ %x He
      rw [Copy.set_self xs _ x hx]
      ihave ⟨Ht, Htback⟩ := ownSlice_elem_acc (sint.Z iv) y tl (DFrac.own 1) ys Hi1.1 hy $$ Htl
      wp_apply wp_Store.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) tl) y x hEi $$ [$Ht] as Ht
      ihave Htl := Htback $$ %x Ht
      try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      have hi1 : sint.Z (iv + W64 1) = sint.Z iv + 1 := by word
      refine ⟨by omega, by omega, by simp [List.length_set]; omega, ?_⟩
      intro k hk
      rw [List.getElem?_set]
      by_cases hkk : (sint.Z iv).toNat = k
      · subst hkk; simp [hit, hx]
      · simp only [hkk, ite_false]; exact Hi1.2.2.2 k (by omega)
    · have hiv : sint.Z iv = sint.Z nv := by
        have : ¬ sint.Z iv < sint.Z nv := by
          first | simpa using Hif | (intro h; apply Hif; simp [h])
        omega
      have hys : ∀ k : Nat, k < (sint.Z nv).toNat → ys[k]? = xs[k]? := by
        intro k hk; exact Hi1.2.2.2 k (by omega)
      have hysl : ys.length = (sint.Z nv).toNat := Hi1.2.2.1
      ihave HI2 : iprop(∃ (iv : w64) (zs : List V), "i" ∷ i_ptr ↦ iv ∗ "Hd" ∷ sd ↦* zs ∗
          "%Hi2" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z nv ∧ zs.length = xd.length ∧
            (∀ k : Nat, k < (sint.Z iv).toNat → zs[k]? = xs[k]?) ∧
            (∀ k : Nat, (sint.Z iv).toNat ≤ k → zs[k]? = xd[k]?)⌝) $$ [i Hd]
      · iexists _, _
        iframe
        ipureintro
        refine ⟨by word, by word, rfl, ?_, ?_⟩
        · intro k hk; simp at hk
        · intro k _; rfl
      wp_for HI2
      wp_if_destruct
      · have hiv2 : sint.Z iv < sint.Z nv := by
          first | simpa using Hif | (have h := go.intoVal_inj Hif; simpa using h)
        have hzt : (sint.Z iv).toNat < zs.length := by omega
        have hyt : (sint.Z iv).toNat < ys.length := by omega
        obtain ⟨z, hz⟩ : ∃ z, zs[(sint.Z iv).toNat]? = some z := ⟨_, List.getElem?_eq_getElem hzt⟩
        obtain ⟨y, hy⟩ : ∃ y, ys[(sint.Z iv).toNat]? = some y := ⟨_, List.getElem?_eq_getElem hyt⟩
        wp_apply wp_SliceIndex (V := V) #null bd (DFrac.own 1) sd iv Hi2.1 (by omega) $$ [$Hbd] as Hbd
        wp_apply wp_SliceIndex (V := V) #null bt (DFrac.own 1) tl iv Hi2.1 (by omega) $$ [$Hbt] as Hbt
        ihave ⟨Ht, Htback⟩ := ownSlice_elem_acc (sint.Z iv) y tl (DFrac.own 1) ys Hi2.1 hy $$ Htl
        wp_apply wp_Load.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) tl) (DFrac.own 1) y hEi hEn $$ [$Ht] as Ht
        ihave Htl := Htback $$ %y Ht
        rw [Copy.set_self ys _ y hy]
        ihave ⟨He, Heback⟩ := ownSlice_elem_acc (sint.Z iv) z sd (DFrac.own 1) zs Hi2.1 hz $$ Hd
        wp_apply wp_Store.1 (T := E) (Tu := uE) (sliceIndexRef V (sint.Z iv) sd) z y hEi $$ [$He] as He
        ihave Hd := Heback $$ %y He
        try wp_auto
        wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro
        have hi1 : sint.Z (iv + W64 1) = sint.Z iv + 1 := by word
        have hxy : xs[(sint.Z iv).toNat]? = some y := by rw [← hys _ (by omega)]; exact hy
        refine ⟨by omega, by omega, by simp [List.length_set]; omega, ?_, ?_⟩
        · intro k hk
          rw [List.getElem?_set]
          by_cases hkk : (sint.Z iv).toNat = k
          · subst hkk; simp [hzt, hxy]
          · simp only [hkk, ite_false]; exact Hi2.2.2.2.1 k (by omega)
        · intro k hk
          rw [List.getElem?_set]
          have hkk : (sint.Z iv).toNat ≠ k := by omega
          simp only [hkk, ite_false]; exact Hi2.2.2.2.2 k (by omega)
      · have hiv2 : sint.Z iv = sint.Z nv := by
          have : ¬ sint.Z iv < sint.Z nv := by
            first | simpa using Hif | (intro h; apply Hif; simp [h])
          omega
        try wp_auto
        have hval : nv = W64 (min (xd.length : Int) (xs.length : Int)) := by
          have h1 : min (xd.length : Int) (xs.length : Int) = ((min xd.length xs.length : Nat) : Int) := by omega
          rw [h1, ← hnv]
          word
        have hlist : zs = List.take (min xd.length xs.length) xs ++ List.drop (min xd.length xs.length) xd := by
          apply List.ext_getElem?
          intro k
          by_cases hk : k < min xd.length xs.length
          · rw [Hi2.2.2.2.1 k (by omega)]
            rw [List.getElem?_append_left (by simp; omega)]
            simp [List.getElem?_take, hk]
          · rw [Hi2.2.2.2.2 k (by omega)]
            rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.getElem?_drop, List.length_take]
            congr 1
            omega
        rw [hval, hlist]
        iapply HΦ
        iframe

end proof

end Perennial
