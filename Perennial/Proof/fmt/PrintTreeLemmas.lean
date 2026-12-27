/-
`printValue` of a printable value (`HoldsTree`) at any depth: the last part of
`fmt.pp.printValue.spec`, by induction on the size of the tree.
-/
module

public import Perennial.Proof.fmt.ElemLemmas
public import Perennial.Proof.fmt.OutLemmas
public import Perennial.Spec.fmt.pp__printValue
public import Perennial.Spec.fmt.pp__fmtBool
public import Perennial.Spec.fmt.pp__fmtInteger
public import Perennial.Spec.fmt.pp__fmtString
public import Perennial.Spec.fmt.pp__handleMethods
public import Perennial.Spec.fmt.getField
public import Perennial.Spec.fmt.buffer__writeByte
public import Perennial.Spec.fmt.buffer__writeString
public import Perennial.Spec.reflect.Value__Kind
public import Perennial.Spec.reflect.Value__Bool
public import Perennial.Spec.reflect.Value__Int
public import Perennial.Spec.reflect.Value__Uint
public import Perennial.Spec.reflect.Value__String
public import Perennial.Spec.reflect.Value__IsValid
public import Perennial.Spec.reflect.Value__CanInterface
public import Perennial.Spec.reflect.Value__Interface
public import Perennial.Spec.reflect.Value__NumField
public import Perennial.Spec.internal.fmtsort.Sort

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

private theorem set_self {α : Type _} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l.set i x = l := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self h1

theorem fmt.printTree
    (wp_fmtBool : fmt.pp.fmtBool.spec (GF := GF) (hG := hG))
    (wp_fmtInteger : fmt.pp.fmtInteger.spec (GF := GF) (hG := hG))
    (wp_fmtString : fmt.pp.fmtString.spec (GF := GF) (hG := hG))
    (wp_handleMethods : fmt.pp.handleMethods.spec (GF := GF) (hG := hG))
    (wp_getField : fmt.getField.spec (GF := GF) (hG := hG))
    (wp_writeByte : fmt.buffer.writeByte.spec (GF := GF) (hG := hG))
    (wp_writeString : fmt.buffer.writeString.spec (GF := GF) (hG := hG))
    (wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG))
    (wp_Bool : reflect.Value.Bool.spec (GF := GF) (hG := hG))
    (wp_Int : reflect.Value.Int.spec (GF := GF) (hG := hG))
    (wp_Uint : reflect.Value.Uint.spec (GF := GF) (hG := hG))
    (wp_String : reflect.Value.String.spec (GF := GF) (hG := hG))
    (wp_IsValid : reflect.Value.IsValid.spec (GF := GF) (hG := hG))
    (wp_CanInterface : reflect.Value.CanInterface.spec (GF := GF) (hG := hG))
    (wp_Interface : reflect.Value.Interface.spec (GF := GF) (hG := hG))
    (wp_NumField : reflect.Value.NumField.spec (GF := GF) (hG := hG))
    (wp_Elem : reflect.Value.Elem.spec (GF := GF) (hG := hG))
    (wp_Sort : internal.fmtsort.Sort.spec (GF := GF) (hG := hG))
    (wp_compare : internal.fmtsort.compare.spec (GF := GF) (hG := hG)) (N : Nat) :
    ∀ {T : go.GoType} (X : GoVal (GF := GF) T) (t : Tree) (R : IProp GF) (p : Loc)
    (v : reflect.Value) (dq : DFrac) (bs : GoString) (depth : w64) (ro : w64)
    (verb : w8), verb = verb_v → sizeOf t < N → v.flag' &&& W64 96 = ro → HoldsTree ro T X t R →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter p bs noFlags (W64 0) (W64 0) ∗
        v.holds T dq X.x ∗ R }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue")) (Val #v))
        (Val #(W32 (uint.nat verb)))) (Val #depth))
    {{ RET #(); isPrinter p (bs ++ t.text) noFlags (W64 0) (W64 0) ∗ v.holds T dq X.x ∗ R }} := by
  induction N with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | succ N IH =>
  intro T X t R p v dq bs depth ro vb hverb hN hro h
  obtain ⟨k0, hkind0⟩ := h.kind
  have hkl0 := reflect.kindOf_lt hkind0
  haveI := h.notLayoutModelled
  haveI := X.intoValTyped
  haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
  have hnil : {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        isPrinterA (GF := GF) p interface.nil bs noFlags (W64 0) (W64 0) }}
      (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"handleMethods")) (Val #(W32 (uint.nat vb))))
    {{ RET #false; isPrinterA p interface.nil bs noFlags (W64 0) (W64 0) }} := by
    rw [hverb]; exact wp_handleMethods.2.2 p bs noFlags (W64 0) (W64 0) rfl
  wp_start as ⟨Hp, Hv, HR⟩
  ihave %hv := reflect.Value.holds_kind hkind0 $$ Hv
  have hf0 : v.flag' ≠ W64 0 := by
    intro h0
    have h1 := hv.2.1
    rw [h0, show (W64 0 &&& W64 31 : w64) = W64 0 by decide] at h1
    exact (reflect.kindFlag_ne_zero k0 (reflect.kindOf_pos hkind0) hkl0).1 h1.symm
  iunfold isPrinter at Hp
  icases Hp with ⟨%x0, Hp⟩
  iunfold isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  -- the methods of a value that can be read out: it has none
  wp_join iprop(∃ a : GoInterface, p_ptr ↦ p ∗ depth_ptr ↦ depth ∗
      verb_ptr ↦ (W32 (uint.nat vb) : w32) ∗ value_ptr ↦ v ∗
      isPrinterA p a bs noFlags (W64 0) (W64 0) ∗ v.holds T dq X.x) at next
    with [p depth verb value Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe Hv]
    as ⟨%a, p, depth, verb, value, Hp, Hv⟩
  · wp_if_destruct
    · wp_apply wp_IsValid
      rw [show (!decide (v.flag' = W64 0)) = true by rw [decide_eq_false hf0]; rfl]
      wp_auto
      wp_apply wp_CanInterface _ hf0
      by_cases hr0 : v.flag' &&& W64 96 = W64 0
      · rw [decide_eq_true hr0]
        wp_auto
        cases hi : go.isInterfaceType (_root_.Perennial.underlying T)
        · obtain ⟨n, d, hd⟩ := h.direct hi
          wp_apply (wp_Interface.2.2.1 v (T := T) (u := _root_.Perennial.underlying T) n d dq X.x hi hd
            hr0) $$ [$Hv] as Hv
          wp_apply (wp_handleMethods.2.1 p (interface.mkOk T #X.x) ⟨T, #X.x⟩ bs noFlags (W64 0) (W64 0)
            vb rfl (h.quiet hi (hro.symm.trans hr0)) rfl (by rw [hverb]; decide)) $$
            [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
          · unfold isPrinterA; iframe
          wp_join_done
        · obtain ⟨⟨elems, hu⟩, hc⟩ := h.iface_cases hi
          haveI : T ↓u go.InterfaceType elems := ⟨hu⟩
          have hf608 : v.flag' &&& W64 608 = W64 0 := by
            rw [show (W64 608 : w64) = W64 96 ||| W64 512 by decide, BitVec.and_or_distrib_left, hr0,
              hv.2.2]
            rfl
          ihave ⟨%q, %hq, Hq, Hclose⟩ := reflect.Value.holds_indirect (T := T)
            (u := go.InterfaceType elems) (k := 20) rfl (by omega) (by omega) (by decide) v dq X.x $$ Hv
          rcases hc with ⟨-, hx⟩ | ⟨T', X', n, d, t', -, hx, hni, -, h'⟩
          · wp_apply (wp_Interface.2.2.2 v (T := T) q dq X.x interface.nil hx hq.2.1.1 hq.2.1.2 hf608)
              $$ [$Hq] as Hq
            wp_apply hnil $$
              [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
            · unfold isPrinterA; iframe
            ihave Hv := Hclose $$ Hq
            wp_join_done
          · wp_apply (wp_Interface.2.2.2 v (T := T) q dq X.x _ hx hq.2.1.1 hq.2.1.2 hf608)
              $$ [$Hq] as Hq
            wp_apply (wp_handleMethods.2.1 p (interface.mkOk T' #X'.x) ⟨T', #X'.x⟩ bs noFlags (W64 0)
              (W64 0) vb rfl (h'.quiet hni (by rw [← hro, hr0]; decide)) rfl (by rw [hverb]; decide)) $$
              [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
            · unfold isPrinterA; iframe
            ihave Hv := Hclose $$ Hq
            wp_join_done
      · rw [decide_eq_false hr0]
        wp_auto
        wp_join_done
        unfold isPrinterA; iframe
    · wp_join_done
      unfold isPrinterA; iframe
  clear hkind0 hkl0 hv
  iunfold isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v1, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  wp_apply wp_Kind
  cases h with
  | bool b =>
    ihave ⟨%q, %hq, Hq, Hclose⟩ := reflect.Value.holds_indirect (T := T) (u := go.bool) (k := 1)
      kindOf_bool (by omega) (by omega) (by decide) v dq b $$ Hv
    have hk : v.flag' &&& W64 31 = W64 1 := hq.2.1.2
    rw [hk]
    wp_auto
    wp_apply (wp_Bool (T := T) v q dq b hq.2.1) $$ [$Hq] as Hq
    wp_apply (wp_fmtBool p interface.nil bs (W64 0) (W64 0) b vb (Or.inl hverb)) $$
      [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
    · unfold isPrinterA; iframe
    ihave Hv := Hclose $$ Hq
    iapply HΦ
    iframe Hv
    unfold isPrinter
    iexists interface.nil
    simp only [Tree.text]
    iexact Hp
  | str s =>
    ihave ⟨%q, %hq, Hq, Hclose⟩ := reflect.Value.holds_indirect (T := T) (u := go.string) (k := 24)
      kindOf_string (by omega) (by omega) (by decide) v dq s $$ Hv
    have hk : v.flag' &&& W64 31 = W64 24 := hq.2.1.2
    rw [hk]
    wp_auto
    wp_apply (wp_String.1 (T := T) v q dq s hq.2.1) $$ [$Hq] as Hq
    wp_apply (wp_fmtString p interface.nil bs (W64 0) (W64 0) s vb (Or.inr (Or.inl hverb))
      (by rw [hverb]; intro h; exact absurd h (by decide))) $$
      [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as ⟨%o, %Ho, Hp⟩
    · unfold isPrinterA; iframe
    have ho : o = s := by
      subst hverb
      rcases Ho with h | h
      · exact absurd h (by decide)
      · rw [h, ite_eq_right (by decide)]
    subst ho
    ihave Hv := Hclose $$ Hq
    iapply HΦ
    iframe Hv
    unfold isPrinter
    iexists interface.nil
    simp only [Tree.text]
    iexact Hp
  | @int _ V _ _ _ u _ _ _ k x y _ hku hk1 hk2 _ =>
    obtain ⟨hni, hnn⟩ := reflect.not_interface_of_kind hku (by omega)
    have heT : go.convertExposed T = false := reflect.convertExposed_of_kind (u := u) hku (by omega)
    ihave ⟨%q, %hq, Hq, Hclose⟩ := reflect.Value.holds_indirect (T := T) (u := u) (k := k)
      hku (by omega) (by omega) (by unfold reflect.directKind; exact decide_eq_false (by omega)) v dq x $$ Hv
    have hk := hq.2.1.2
    have hio : (Mod.width none).IntOk vb := ⟨Or.inr (Or.inl hverb), trivial⟩
    have hkm : W64 k ∈ [W64 2, W64 3, W64 4, W64 5, W64 6] := by
      have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hks : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hks with rfl | rfl | rfl | rfl | rfl <;>
    · rw [hk]
      wp_auto
      wp_apply (wp_Int (V := V) (T := T) (u := u) v q dq x y hni hnn heT hq.2.1 hkm) $$ [$Hq] as Hq
      simp only [signed]
      wp_apply (wp_fmtInteger p interface.nil bs (Mod.width none) y true vb hio) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
      · unfold isPrinterA; iframe
      ihave Hv := Hclose $$ Hq
      iapply HΦ
      iframe Hv
      unfold isPrinter
      iexists interface.nil
      iExactEq Hp
      have ho : (Mod.width none).intOut vb (sint.Z y) = decimalPad 0 (sint.Z y) := by
        subst hverb
        show widthPad 10 false 0 _ = _
        rw [widthPad_false _ _ _ (Or.inl rfl)]; rfl
      simp only [Tree.text, ho]
      rfl
  | @uint _ V _ _ _ u _ _ _ k x y _ hku hk1 hk2 _ =>
    obtain ⟨hni, hnn⟩ := reflect.not_interface_of_kind hku (by omega)
    have heT : go.convertExposed T = false := reflect.convertExposed_of_kind (u := u) hku (by omega)
    ihave ⟨%q, %hq, Hq, Hclose⟩ := reflect.Value.holds_indirect (T := T) (u := u) (k := k)
      hku (by omega) (by omega) (by unfold reflect.directKind; exact decide_eq_false (by omega)) v dq x $$ Hv
    have hk := hq.2.1.2
    have hio : (Mod.width none).IntOk vb := ⟨Or.inr (Or.inl hverb), trivial⟩
    have hkm : W64 k ∈ [W64 7, W64 8, W64 9, W64 10, W64 11, W64 12] := by
      have : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hks : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases hks with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [hk]
      wp_auto
      wp_apply (wp_Uint (V := V) (T := T) (u := u) v q dq x y hni hnn heT hq.2.1 hkm) $$ [$Hq] as Hq
      simp only [unsigned]
      wp_apply (wp_fmtInteger p interface.nil bs (Mod.width none) y false vb hio) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
      · unfold isPrinterA; iframe
      ihave Hv := Hclose $$ Hq
      iapply HΦ
      iframe Hv
      unfold isPrinter
      iexists interface.nil
      iExactEq Hp
      have ho : (Mod.width none).intOut vb (uint.Z y) = decimalPad 0 (uint.Z y) := by
        subst hverb
        show widthPad 10 false 0 _ = _
        rw [widthPad_false _ _ _ (Or.inl rfl)]; rfl
      simp only [Tree.text, ho]
      rfl
  | @nil _ Y _ _ _ elems _ _ _ y hy =>
    ihave ⟨%q, %hq, Hq, Hclose⟩ := reflect.Value.holds_indirect (T := T)
      (u := go.InterfaceType elems) (k := 20) rfl (by omega) (by omega) (by decide) v dq y $$ Hv
    have hk : v.flag' &&& W64 31 = W64 20 := hq.2.1.2
    rw [hk]
    wp_auto
    wp_apply (wp_Elem.2.1 v (T := T) q dq y hy hq.2.1.1 hk) $$ [$Hq] as Hq
    wp_apply wp_IsValid
    iunfold fmtOwn at Hfmt
    icases Hfmt with ⟨Hfb, Hff, Hfw, Hfp⟩
    wp_auto
    rw [show (nilAngleString : val) = #(go!"<nil>") from rfl]
    wp_apply (wp_writeString _ bs go!"<nil>") $$ [Hbuf] as Hbuf
    · iexact Hbuf
    ihave Hv := Hclose $$ Hq
    iapply HΦ
    iframe Hv
    unfold isPrinter isPrinterA fmtOwn
    iexists interface.nil
    simp only [Tree.text]
    iframe
  | @iface _ Y _ _ _ elems _ _ _ y T' X' t' _ hy hni h' =>
    ihave ⟨%q, %hq, Hq, Hclose⟩ := reflect.Value.holds_indirect (T := T)
      (u := go.InterfaceType elems) (k := 20) rfl (by omega) (by omega) (by decide) v dq y $$ Hv
    have hk : v.flag' &&& W64 31 = W64 20 := hq.2.1.2
    obtain ⟨n, d, hd⟩ := h'.direct hni
    rw [hk]
    wp_auto
    wp_apply (wp_Elem_iface wp_Elem v (T := T) q dq y X' n d t' R hy hni hd h' hq.2.1.1 hk) $$ [$Hq]
      as %w ⟨%hw, Hq, Hw⟩
    wp_apply wp_IsValid
    rw [decide_eq_false hw.2]
    wp_auto
    wp_apply (IH X' t' R p w (DFrac.own 1) bs (depth + W64 1) _ vb hverb (by simp at hN; omega)
      hw.1 (by rw [← hro, reflect.flagRo_bits] at h'; exact h')) $$
      [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe Hw HR] as ⟨Hp, -, HR⟩
    · unfold isPrinter isPrinterA; iframe
    ihave Hv := Hclose $$ Hq
    iapply HΦ
    iframe Hv HR
    simp only [Tree.text]
    iexact Hp
  | @struct _ V _ _ _ fs _ _ _ x n l _ hfs hlen hdir hsplit hnames htrees =>
    ihave %hk := reflect.Value.holds_kind (u := go.StructType fs) (k := 25) rfl $$ Hv
    iunfold reflect.Value.holds at Hv
    icases Hv with ⟨%hv, (%hd | ⟨%q, %hq, Hq⟩)⟩
    · obtain ⟨⟨n', hn'⟩, -⟩ := hd
      cases reflect.directIfaceN_det hdir hn'
    ihave Hq := (hsplit q dq).1 $$ Hq
    icases Hq with ⟨%hqn, Hfs⟩
    have hk25 : v.flag' &&& W64 31 = W64 25 := hk.2.1
    rw [hk25]
    iunfold fmtOwn at Hfmt
    icases Hfmt with ⟨Hfb, Hff, Hfw, Hfp⟩
    wp_auto
    wp_apply wp_writeByte _ bs (W8 123) $$ [Hbuf] as Hbuf
    · iexact Hbuf
    have hll : fs.length = l.length := by rw [hfs, List.length_map]
    generalize htx : l.map (fun f => f.tree.text) = txts
    have htl : txts.length = l.length := by rw [← htx, List.length_map]
    ihave IHl : iprop(∃ (n : w64),
        "i" ∷ i_ptr ↦ n ∗
        "Hp" ∷ isPrinter p (bs ++ W8 123 :: spaced (txts.take (sint.nat n))) noFlags (W64 0) (W64 0) ∗
        "Hfs" ∷ ([∗list] f ∈ l, structFieldRef V (go.fieldDeclName f.decl) q ↦{dq} f.X.x) ∗
        "HR" ∷ ([∗list] f ∈ l, f.R) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (l.length : Int)⌝) $$
      [i Hbuf Hfb Hff Hfw Hfp Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe Hfs HR]
    · iexists (W64 0)
      rw [show sint.nat (W64 0) = 0 by rfl, List.take_zero, show spaced [] = [] from rfl]
      iframe i Hfs HR
      isplitl
      · unfold isPrinter isPrinterA fmtOwn
        iexists _
        iframe
      · ipureintro
        constructor <;> word
    wp_for IHl
    iunfold isPrinter at Hp
    icases Hp with ⟨%x1, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v2, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    iunfold fmtOwn at Hfmt
    icases Hfmt with ⟨Hfb, Hff, Hfw, Hfp⟩
    wp_apply (wp_NumField (S := T) (fs := fs) v hk.1 hk25)
    wp_if_destruct
    · have hlt : sint.Z n < sint.Z (W64 fs.length) := by
        simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
      have Hlt : sint.nat n < l.length := by word
      obtain ⟨f, hf⟩ : ∃ f, l[sint.nat n]? = some f := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have hfm : f ∈ l := List.mem_of_getElem? hf
      have htn : txts[sint.nat n]? = some f.tree.text := by
        rw [← htx, List.getElem?_map, hf]; rfl
      wp_join iprop(i_ptr ↦ n ∗ p_ptr ↦ p ∗
          bufferOwn (p.[pp, go!"buf"]) (bs ++ W8 123 :: (spaced (txts.take (sint.nat n)) ++
            (if sint.nat n = 0 then [] else [W8 32]))) ∗
          (p.[pp, go!"fmt"]).[fmt.fmt, go!"fmtFlags"] ↦ noFlags) at next with [i p Hbuf Hff]
          as ⟨i, p, Hbuf, Hff⟩
      · wp_if_destruct
        · wp_apply wp_writeByte _ (bs ++ W8 123 :: spaced (txts.take (sint.nat n))) (W8 32) $$ [Hbuf]
            as Hbuf
          · iexact Hbuf
          rw [ite_eq_right (show sint.nat n ≠ 0 by word)]
          simp only [List.append_assoc, List.cons_append]
          wp_join_done
        · rw [ite_eq_left (show sint.nat n = 0 by word), List.append_nil]
          wp_join_done
      icases (BigSepL.bigSepL_lookup_acc hf).1 $$ Hfs with ⟨Hf, Hfsback⟩
      icases (BigSepL.bigSepL_lookup_acc hf).1 $$ HR with ⟨HRf, HRback⟩
      have hfd : fs[sint.nat n]? = some f.decl := by rw [hfs, List.getElem?_map, hf]; rfl
      wp_apply (wp_getField (S := T) (fs := fs) (V := V) f.decl f.exported v q n f.X f.tree f.R dq
        hk.1 hq.2 hk25 hq.1 hqn hlen Hn.1 hfd (hnames f hfm).1 (hnames f hfm).2.1
        (hnames f hfm).2.2
        (by rw [hro]; exact htrees f hfm)) $$ [$Hf] as %w %T' %X' %t' %dq' ⟨%hw, Hw, Hwback⟩
      have hsz : sizeOf t' < N := by
        have h1 : f.tree ∈ l.map (·.tree) := List.mem_map_of_mem hfm
        have h2 := List.sizeOf_lt_of_mem h1
        simp only [Tree.struct.sizeOf_spec] at hN
        omega
      wp_apply (IH X' t' f.R p w dq' _ (depth + W64 1) _ vb hverb hsz rfl hw.1) $$
        [Hbuf Hfb Hff Hfw Hfp Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe Hw HRf] as ⟨Hp, Hw, HRf⟩
      · unfold isPrinter isPrinterA fmtOwn; iframe
      ihave Hf := Hwback $$ Hw
      ihave Hfs := Hfsback $$ Hf
      ihave HR := HRback $$ HRf
      rw [set_self hf]
      wp_for_post
      iframe
      iexists (n + W64 1)
      iframe
      isplitl [Hp]
      · iExactEq Hp
        rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, spaced_take_succ _ _ _ htn, hw.2.1]
        simp only [List.append_assoc, List.cons_append]
      · ipureintro
        constructor <;> word
    · have hge : ¬ sint.Z n < sint.Z (W64 fs.length) := by
        simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
      have hfalse : decide (sint.Z n < sint.Z (W64 fs.length)) = false := decide_eq_false hge
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_writeByte _ (bs ++ W8 123 :: spaced (txts.take (sint.nat n))) (W8 125) $$ [Hbuf]
        as Hbuf
      · iexact Hbuf
      rw [List.take_of_length_le (show txts.length ≤ sint.nat n by word)]
      ihave Hq := (hsplit q dq).2 $$ [Hfs]
      · iframe Hfs; ipureintro; exact hqn
      iapply HΦ
      iframe HR
      isplitr [Hq]
      · unfold isPrinter isPrinterA fmtOwn
        simp only [Tree.text, Tree.texts_eq, List.map_map]
        rw [show (Tree.text ∘ fun f : FieldTree (GF := GF) => f.tree) = fun f => f.tree.text from rfl,
          htx]
        simp only [List.append_assoc, List.cons_append]
        iexists _
        iframe
      · unfold reflect.Value.holds
        isplitr
        · ipureintro; exact hv
        iright
        iexists q
        iframe Hq
        ipureintro
        exact hq
  | @map _ K V _ _ _ _ _ _ _ _ Kt Vt _ _ _ _ lt kv nv dv m dqm E l _ hord hkv hnv hsz hl hpair hkeys
      helems =>
    haveI : slices.StrictWeakOrder lt := hord.strictWeakOrder
    obtain ⟨hnlK, kk, dk, hkk, hdk⟩ := hord.kind
    haveI : go.NotLayoutModelled Vt := ⟨reflect.notLayoutModelled_of_directIfaceN hnv⟩
    ihave %hk := reflect.Value.holds_kind (u := go.MapType Kt Vt) (k := 21) rfl $$ Hv
    have hk21 : v.flag' &&& W64 31 = W64 21 := hk.2.1
    icases HR with ⟨Hm, HR⟩
    rw [hk21]
    iunfold fmtOwn at Hfmt
    icases Hfmt with ⟨Hfb, Hff, Hfw, Hfp⟩
    wp_auto
    rw [show (mapString : val) = #(go!"map[") from rfl]
    wp_apply (wp_writeString _ bs go!"map[") $$ [Hbuf] as Hbuf
    · iexact Hbuf
    wp_apply (wp_Sort (M := T) (Kt := Kt) (Vt := Vt) lt hord.strictWeakOrder kk kv 1 nv dk dv v m dq dqm
      E (hord.comparesKeys wp_compare) hkk hkv hdk hnv hsz) $$ [$Hv $Hm]
      as %sl %es ⟨Hv, Hm, %hes, %hsorted, Hsl, Hes⟩
    have hEq := sorted_entries_eq hord.total hes hsorted hl hpair
    have hel : es.length = l.length := by simpa using congrArg List.length hEq
    generalize htx : l.map (fun e => e.keyTree.text ++ W8 58 :: e.elemTree.text) = txts
    have htl : txts.length = l.length := by rw [← htx, List.length_map]
    ihave %Hlen := ownSlice_len $$ Hsl
    rw [List.length_map, hel] at Hlen
    -- the range loop's counter `i` shadows Go's variable `i` (the key)
    rename_i k_ptr
    irename : (k_ptr ↦ Perennial.zero_val w64 : IProp GF) => k
    ihave IHl : iprop(∃ (n kv : w64) (mv : internal.fmtsort.KeyValue),
        "i" ∷ i_ptr ↦ n ∗
        "k" ∷ k_ptr ↦ kv ∗
        "m" ∷ m_ptr ↦ mv ∗
        "Hp" ∷ isPrinter p (bs ++ go!"map[" ++ spaced (txts.take (sint.nat n))) noFlags (W64 0) (W64 0) ∗
        "Hes" ∷ ([∗list] e ∈ es,
          reflect.ownMapEntry Kt Vt v.flag' DFrac.discard (DFrac.own 1) e) ∗
        "HR" ∷ ([∗list] e ∈ l, e.R) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (l.length : Int)⌝) $$
      [i k m Hbuf Hfb Hff Hfw Hfp Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe Hes HR]
    · iexists (W64 0), _, _
      rw [show sint.nat (W64 0) = 0 by rfl, List.take_zero, show spaced [] = [] from rfl,
        List.append_nil]
      iframe i k m Hes HR
      isplitl
      · unfold isPrinter isPrinterA fmtOwn
        iexists _
        iframe
      · ipureintro
        constructor <;> word
    wp_for IHl
    iunfold isPrinter at Hp
    icases Hp with ⟨%x1, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v2, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    iunfold fmtOwn at Hfmt
    icases Hfmt with ⟨Hfb, Hff, Hfw, Hfp⟩
    wp_if_destruct
    · have hlt : sint.Z n < sint.Z sl.len := by simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
      have Hlt : sint.nat n < l.length := by word
      obtain ⟨e', he'⟩ : ∃ e, l[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
      obtain ⟨e, he⟩ : ∃ e, es[sint.nat n]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by rw [hel]; exact Hlt)⟩
      have hem : e' ∈ l := List.mem_of_getElem? he'
      have hee : e.key = e'.key ∧ e.elem = e'.elem := by
        have h1 := congrArg (·[sint.nat n]?) hEq
        simpa [List.getElem?_map, he, he'] using h1
      have htn : txts[sint.nat n]? = some (e'.keyTree.text ++ W8 58 :: e'.elemTree.text) := by
        rw [← htx, List.getElem?_map, he']; rfl
      have hszs : sizeOf e'.keyTree < N ∧ sizeOf e'.elemTree < N := by
        have h1 : (e'.keyTree, e'.elemTree) ∈ l.map (fun e => (e.keyTree, e.elemTree)) :=
          List.mem_map_of_mem (f := fun e : EntryTree (GF := GF) K V => (e.keyTree, e.elemTree)) hem
        have h2 := List.sizeOf_lt_of_mem h1
        simp only [Tree.map.sizeOf_spec, Prod.mk.sizeOf_spec] at hN h2
        omega
      simp only [show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨Hn.1, hlt⟩]
      wp_apply wp_load_slice_index sl (sint.Z n)
        (es.map (fun e => internal.fmtsort.KeyValue.mk e.keyH e.elemH)) (DFrac.own 1)
        (internal.fmtsort.KeyValue.mk e.keyH e.elemH) Hn.1 $$ [Hsl] as Hsl
      · iframe; ipureintro; rw [List.getElem?_map, he]; rfl
      wp_join iprop(k_ptr ↦ n ∗ p_ptr ↦ p ∗
          bufferOwn (p.[pp, go!"buf"]) (bs ++ go!"map[" ++ (spaced (txts.take (sint.nat n)) ++
            (if sint.nat n = 0 then [] else [W8 32]))) ∗
          (p.[pp, go!"fmt"]).[fmt.fmt, go!"fmtFlags"] ↦ noFlags) at next with [k p Hbuf Hff]
          as ⟨k, p, Hbuf, Hff⟩
      · wp_if_destruct
        · wp_apply wp_writeByte _ (bs ++ go!"map[" ++ spaced (txts.take (sint.nat n))) (W8 32) $$ [Hbuf]
            as Hbuf
          · iexact Hbuf
          rw [ite_eq_right (show sint.nat n ≠ 0 by word)]
          simp only [List.append_assoc]
          wp_join_done
        · rw [ite_eq_left (show sint.nat n = 0 by word), List.append_nil]
          wp_join_done
      icases (BigSepL.bigSepL_lookup_acc he).1 $$ Hes with ⟨He, Hesback⟩
      icases (BigSepL.bigSepL_lookup_acc he').1 $$ HR with ⟨HRe, HRback⟩
      iunfold reflect.ownMapEntry at He
      icases He with ⟨Hkh, Heh, %hflags⟩
      rw [hee.1, hee.2]
      have hrok : reflect.flagRo ro = reflect.flagRo v.flag' := by rw [← hro, reflect.flagRo_bits]
      have hrk := hkeys e' hem
      have hre := helems e' hem
      rw [hrok] at hrk hre
      wp_apply (IH ⟨K, e'.key⟩ e'.keyTree iprop(emp) p e.keyH DFrac.discard _ (depth + W64 1) _ vb hverb
        hszs.1 (reflect.and_352_96 hflags.1) hrk) $$
        [Hbuf Hfb Hff Hfw Hfp Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe Hkh] as ⟨Hp, Hkh, -⟩
      · unfold isPrinter isPrinterA fmtOwn; iframe
      iunfold isPrinter at Hp
      icases Hp with ⟨%x3, Hp⟩
      iunfold isPrinterA at Hp
      icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v3, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
      wp_apply (wp_writeByte _ _ (W8 58)) $$ [Hbuf] as Hbuf
      · iexact Hbuf
      wp_apply (IH ⟨V, e'.elem⟩ e'.elemTree e'.R p e.elemH (DFrac.own 1) _ (depth + W64 1) _ vb hverb
        hszs.2 (reflect.and_352_96 hflags.2) hre) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe Heh HRe] as ⟨Hp, Heh, HRe⟩
      · unfold isPrinter isPrinterA; iframe
      ihave Hes := Hesback $$ [Hkh Heh]
      · unfold reflect.ownMapEntry
        rw [hee.1, hee.2]
        iframe
        ipureintro
        exact hflags
      ihave HR := HRback $$ HRe
      rw [set_self he, set_self he']
      wp_for_post
      iframe
      iexists (n + W64 1), _, _
      iframe
      isplitl [Hp]
      · iExactEq Hp
        rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, spaced_take_succ _ _ _ htn]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · ipureintro
        constructor <;> word
    · have hge : ¬ sint.Z n < sint.Z sl.len := by
        simpa only [intoVal_eq_iff, decide_eq_true_eq] using Hif
      wp_apply wp_writeByte _ (bs ++ go!"map[" ++ spaced (txts.take (sint.nat n))) (W8 93) $$ [Hbuf]
        as Hbuf
      · iexact Hbuf
      rw [List.take_of_length_le (show txts.length ≤ sint.nat n by word)]
      iapply HΦ
      iframe Hv Hm HR
      unfold isPrinter isPrinterA fmtOwn
      simp only [Tree.text, Tree.entryTexts_eq, List.map_map]
      rw [show ((fun e : Tree × Tree => e.1.text ++ W8 58 :: e.2.text) ∘
        fun e : EntryTree (GF := GF) K V => (e.keyTree, e.elemTree)) =
          fun e => e.keyTree.text ++ W8 58 :: e.elemTree.text from rfl, htx]
      simp only [List.append_assoc]
      iexists _
      iframe

end proof

end Perennial
