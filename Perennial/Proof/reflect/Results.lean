/-
Results of `reflect` derived from the linked ones, in the vocabulary of `Values.lean`: the
methods of a `reflPtr`, a `reflElem` and the zero `Value`, and the `Type` methods called through
the interface `reflect.Type` on a `reflType`.
-/
module

public import Perennial.Proof.reflect.HoldsLemmas
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.reflect.Values

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace reflect

/-- The flag bits of a `reflPtr`: kind `Pointer` (22), no other bit. -/
theorem ptrFlag_bits :
    W64 22 &&& W64 31 = W64 22 ∧ W64 22 ≠ W64 0 ∧ W64 22 &&& W64 256 = W64 0 ∧
    W64 22 &&& W64 352 ≠ W64 256 ∧ W64 22 &&& W64 96 = W64 0 ∧ W64 22 &&& W64 512 = W64 0 ∧
    W64 22 &&& W64 640 = W64 0 ∧ W64 22 &&& W64 736 = W64 0 ∧ W64 22 &&& W64 128 = W64 0 := by
  decide

/-- `Elem()`'s flag on a `reflPtr`: a `reflElem`'s. -/
theorem elemOfPtr_flag (k : Nat) (hk : k < 27) :
    W64 22 &&& W64 96 ||| W64 128 ||| W64 256 ||| W64 k = W64 k ||| W64 128 ||| W64 256 := by
  revert k; decide

/-- The flag bits of a `reflElem` of a pointer type: kind `Pointer` (22), `flagIndir` and
`flagAddr`. -/
theorem ptrElemFlag_bits :
    (W64 22 ||| W64 128 ||| W64 256) &&& W64 31 = W64 22 ∧
    (W64 22 ||| W64 128 ||| W64 256) &&& W64 512 = W64 0 ∧
    (W64 22 ||| W64 128 ||| W64 256) &&& W64 608 = W64 0 ∧
    (W64 22 ||| W64 128 ||| W64 256) &&& W64 128 ≠ W64 0 := by
  decide

/-- The kinds at which `IsNil` panics. -/
theorem isNil_panic_kinds :
    W64 0 ∉ [W64 18, W64 19, W64 20, W64 21, W64 22, W64 23, W64 26] ∧
    W64 25 ∉ [W64 18, W64 19, W64 20, W64 21, W64 22, W64 23, W64 26] ∧
    W64 0 &&& W64 31 = W64 0 := by
  decide

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- A `reflElem` of a pointer type `*T`, unfolded: kind `Pointer` (22). -/
theorem reflElem_ptr_eq {v : Value} {T : go.GoType} {q : Loc} (h : reflElem v (go.PointerType T) q) :
    v = Value.mk (go.tok (go.PointerType T)) (interface.mkOk (go.PointerType (go.PointerType T)) #q)
      (W64 22 ||| W64 128 ||| W64 256) := by
  obtain ⟨k, hk, hv⟩ := h
  have : go.kindOf (go.PointerType T) = some 22 := by simp [go.kindOf]
  rw [show _root_.Perennial.underlying (go.PointerType T) = go.PointerType T from
    go.is_underlying, this] at hk
  cases hk
  exact hv.trans (by rfl)

/-! ## `ValueOf` and `TypeOf` -/

omit [GooseSemantics] [GooseInterp] in
theorem pointerType_ne_rtype (T : go.GoType) : go.PointerType T ≠ rtype.ty := by
  unfold rtype.ty; simp

/-- `ValueOf(any(p))` for `p : *T`: a `reflPtr`. -/
theorem wp_ValueOf_reflPtr [HasExt reflectExt] (T : go.GoType) (p : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! ValueOf)) (Val #(interface.mkOk (go.PointerType T) #p)))
    {{ (w : Value), RET #w; ⌜reflPtr w T p⌝ }} := by
  iintro %Φ #Hinit HΦ
  wp_apply (reflect.wp_ValueOf (GF := GF) (hG := hG)).1 (t := go.PointerType T)
    (u := go.PointerType T) 22 1 #p (by simp [go.kindOf])
    (directIfaceN_of_kind (u := go.PointerType T) (k := 22) 0 (by simp [go.kindOf]) (by omega)
      (by omega))
  iapply HΦ
  ipureintro
  rfl

/-- `ValueOf(any(x))` for a value `x : V` of a struct type `t` that is not direct (for one
whose last field's type has a kind outside `directKind`, `Array` and `Struct`, such as `int64`:
`directIfaceN_struct_last`): the indirect `Value` of kind `Struct` holding a new variable `q`
holding `x`, on which `IsNil` panics (`Value.wp_IsNil_struct_value`). -/
theorem wp_ValueOf_struct_indirect [HasExt reflectExt] {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    {t : go.GoType} {fs : List go.field_decl} [t ↓u go.StructType fs]
    [IntoValTyped (GF := GF) V t] (x : V) (n : Nat) (hd : directIfaceN n t = some false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! ValueOf)) (Val #(interface.mkOk t #x)))
    {{ (q : Loc), RET #(Value.mk (go.tok t) (interface.mkOk (go.PointerType t) #q)
        (W64 25 ||| W64 128)); q ↦ x }} :=
  (reflect.wp_ValueOf (GF := GF) (hG := hG)).2.1 (u := go.StructType fs) 25 n x
    (by simp [go.kindOf]) hd (by simp [go.isInterfaceType])

/-- `ValueOf(nil)`: the zero `Value`. -/
theorem wp_ValueOf_nil [HasExt reflectExt] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! ValueOf)) (Val #(interface.nil : GoInterface)))
    {{ RET #(_root_.Perennial.zero_val reflect.Value); True }} :=
  (reflect.wp_ValueOf (GF := GF) (hG := hG)).2.2

/-- `TypeOf(i)` for `i` holding a value of type `t`: a `reflType`. -/
theorem wp_TypeOf_reflType [HasExt reflectExt] (t : go.GoType) (v : val) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! TypeOf)) (Val #(interface.mkOk t v)))
    {{ (rt : Type'), RET #rt; ⌜reflType rt t⌝ }} := by
  iintro %Φ #Hinit HΦ
  wp_apply (reflect.wp_TypeOf (GF := GF) (hG := hG)).1 t v
  iapply HΦ
  ipureintro
  rfl

/-- `TypeOf(nil)`: the nil `Type`. -/
theorem wp_TypeOf_nil [HasExt reflectExt] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! TypeOf)) (Val #(interface.nil : GoInterface)))
    {{ RET #(interface.nil : GoInterface); True }} :=
  (reflect.wp_TypeOf (GF := GF) (hG := hG)).2

/-! ## `Value.Kind` -/

theorem Value.wp_Kind_reflPtr (w : Value) (T : go.GoType) (p : Loc) (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"Kind")) (Val #()))
    {{ RET #(W64 22); True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  have h := (reflect.Value.wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG)) w
  rwa [hf, ptrFlag_bits.1] at h

theorem Value.wp_Kind_reflElem (v : Value) (T : go.GoType) (p : Loc) (k : Nat)
    (h : reflElem v T p) (hk : go.kindOf (_root_.Perennial.underlying T) = some k) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"Kind")) (Val #()))
    {{ RET #(W64 k); True }} := by
  obtain ⟨k', hk', hv⟩ := h
  rw [hk] at hk'
  cases hk'
  have hf : v.flag' = W64 k ||| W64 128 ||| W64 256 := by rw [hv]
  have h := (reflect.Value.wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG)) v
  rwa [hf, (elemFlag_bits k (kindOf_lt hk)).1] at h

theorem Value.wp_Kind_zero :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val ((_root_.Perennial.zero_val reflect.Value) @!! Value.ty @!! go!"Kind")) (Val #()))
    {{ RET #(W64 0); True }} := by
  have hf : (_root_.Perennial.zero_val reflect.Value).flag' = W64 0 := rfl
  have h := (reflect.Value.wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG)) (_root_.Perennial.zero_val reflect.Value)
  rwa [hf, isNil_panic_kinds.2.2] at h

/-! ## `Value.IsValid`, `CanAddr`, `CanSet`, `CanInterface` -/

theorem Value.wp_IsValid_reflPtr (w : Value) (T : go.GoType) (p : Loc) (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"IsValid")) (Val #()))
    {{ RET #true; True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  have h := (reflect.Value.wp_IsValid : reflect.Value.IsValid.spec (GF := GF) (hG := hG)) w
  rwa [hf, decide_eq_true ptrFlag_bits.2.1] at h

theorem Value.wp_IsValid_reflElem (v : Value) (T : go.GoType) (p : Loc) (h : reflElem v T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"IsValid")) (Val #()))
    {{ RET #true; True }} := by
  obtain ⟨k, hk, hv⟩ := h
  have hf : v.flag' = W64 k ||| W64 128 ||| W64 256 := by rw [hv]
  have h := (reflect.Value.wp_IsValid : reflect.Value.IsValid.spec (GF := GF) (hG := hG)) v
  rwa [hf, decide_eq_true (elemFlag_bits k (kindOf_lt hk)).2.1] at h

theorem Value.wp_IsValid_zero :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val ((_root_.Perennial.zero_val reflect.Value) @!! Value.ty @!! go!"IsValid"))
        (Val #()))
    {{ RET #false; True }} := by
  have hf : (_root_.Perennial.zero_val reflect.Value).flag' = W64 0 := rfl
  have h := (reflect.Value.wp_IsValid : reflect.Value.IsValid.spec (GF := GF) (hG := hG)) (_root_.Perennial.zero_val reflect.Value)
  rwa [hf, decide_eq_false (fun h => h rfl)] at h

theorem Value.wp_CanAddr_reflPtr (w : Value) (T : go.GoType) (p : Loc) (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"CanAddr")) (Val #()))
    {{ RET #false; True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  have h := (reflect.Value.wp_CanAddr : reflect.Value.CanAddr.spec (GF := GF) (hG := hG)) w
  rwa [hf, decide_eq_false (fun h => h ptrFlag_bits.2.2.1)] at h

theorem Value.wp_CanAddr_reflElem (v : Value) (T : go.GoType) (p : Loc) (h : reflElem v T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"CanAddr")) (Val #()))
    {{ RET #true; True }} := by
  obtain ⟨k, hk, hv⟩ := h
  have hf : v.flag' = W64 k ||| W64 128 ||| W64 256 := by rw [hv]
  have h := (reflect.Value.wp_CanAddr : reflect.Value.CanAddr.spec (GF := GF) (hG := hG)) v
  rwa [hf, decide_eq_true (elemFlag_bits k (kindOf_lt hk)).2.2.1] at h

theorem Value.wp_CanSet_reflPtr (w : Value) (T : go.GoType) (p : Loc) (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"CanSet")) (Val #()))
    {{ RET #false; True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  have h := (reflect.Value.wp_CanSet : reflect.Value.CanSet.spec (GF := GF) (hG := hG)) w
  rwa [hf, decide_eq_false ptrFlag_bits.2.2.2.1] at h

theorem Value.wp_CanSet_reflElem (v : Value) (T : go.GoType) (p : Loc) (h : reflElem v T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"CanSet")) (Val #()))
    {{ RET #true; True }} := by
  obtain ⟨k, hk, hv⟩ := h
  have hf : v.flag' = W64 k ||| W64 128 ||| W64 256 := by rw [hv]
  have h := (reflect.Value.wp_CanSet : reflect.Value.CanSet.spec (GF := GF) (hG := hG)) v
  rwa [hf, decide_eq_true (elemFlag_bits k (kindOf_lt hk)).2.2.2.1] at h

theorem Value.wp_CanInterface_reflPtr (w : Value) (T : go.GoType) (p : Loc)
    (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"CanInterface")) (Val #()))
    {{ RET #true; True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  have h := (reflect.Value.wp_CanInterface : reflect.Value.CanInterface.spec (GF := GF) (hG := hG)) w
    (by rw [hf]; exact ptrFlag_bits.2.1)
  rwa [hf, decide_eq_true ptrFlag_bits.2.2.2.2.1] at h

theorem Value.wp_CanInterface_reflElem (v : Value) (T : go.GoType) (p : Loc)
    (h : reflElem v T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"CanInterface")) (Val #()))
    {{ RET #true; True }} := by
  obtain ⟨k, hk, hv⟩ := h
  have hb := elemFlag_bits k (kindOf_lt hk)
  have hf : v.flag' = W64 k ||| W64 128 ||| W64 256 := by rw [hv]
  have h := (reflect.Value.wp_CanInterface : reflect.Value.CanInterface.spec (GF := GF) (hG := hG)) v (by rw [hf]; exact hb.2.1)
  rwa [hf, decide_eq_true hb.2.2.2.2.1] at h

/-! ## `Value.Type` -/

theorem Value.wp_Type_reflPtr (w : Value) (T : go.GoType) (p : Loc) (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"Type")) (Val #()))
    {{ (rt : Type'), RET #rt; ⌜reflType rt (go.PointerType T)⌝ }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  have ht : w.typ_' = go.tok (go.PointerType T) := by rw [h]
  iintro %Φ #Hinit HΦ
  wp_apply reflect.Value.wp_Type w (by rw [hf]; exact ptrFlag_bits.2.1)
    (by rw [hf]; exact ptrFlag_bits.2.2.2.2.2.1)
  iapply HΦ
  ipureintro
  rw [ht]
  rfl

theorem Value.wp_Type_reflElem (v : Value) (T : go.GoType) (p : Loc) (h : reflElem v T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"Type")) (Val #()))
    {{ (rt : Type'), RET #rt; ⌜reflType rt T⌝ }} := by
  obtain ⟨k, hk, hv⟩ := h
  have hb := elemFlag_bits k (kindOf_lt hk)
  have hf : v.flag' = W64 k ||| W64 128 ||| W64 256 := by rw [hv]
  have ht : v.typ_' = go.tok T := by rw [hv]
  iintro %Φ #Hinit HΦ
  wp_apply reflect.Value.wp_Type v (by rw [hf]; exact hb.2.1) (by rw [hf]; exact hb.2.2.2.2.2)
  iapply HΦ
  ipureintro
  rw [ht]
  rfl

/-! ## `Value.Interface` -/

/-- `w.Interface()` of a `reflPtr`: `any(p)`. -/
theorem Value.wp_Interface_reflPtr [HasExt reflectExt] (w : Value) (T : go.GoType) (p : Loc) (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"Interface")) (Val #()))
    {{ RET #(interface.mkOk (go.PointerType T) #p); True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  exact reflect.Value.wp_Interface.1 w T p (by rw [h]) (by rw [h]) (by rw [hf]; exact ptrFlag_bits.1)
    (by rw [hf]; exact ptrFlag_bits.2.2.2.2.2.2.2.1)

/-- `v.Interface()` of a `reflElem` of a pointer variable `q : **T` holding `p` (`Elem()` of a
`reflPtr` of a `**T`, or `Index(i)` of a slice of `*T`): `any(p)`. -/
theorem Value.wp_Interface_reflElem_ptr [HasExt reflectExt] (v : Value) (T : go.GoType) (q : Loc)
    (dq : DFrac) (p : Loc) (h : reflElem v (go.PointerType T) q) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} p }}
      (App (Val (v @!! Value.ty @!! go!"Interface")) (Val #()))
    {{ RET #(interface.mkOk (go.PointerType T) #p); q ↦{dq} p }} := by
  have hv := reflElem_ptr_eq h
  exact reflect.Value.wp_Interface.2.1 v (P := go.PointerType T) (E := T) q dq p (by rw [hv])
    (by rw [hv]) (by rw [hv]; exact ptrElemFlag_bits.1) (by rw [hv]; exact ptrElemFlag_bits.2.2.1)
    (by rw [hv]; exact ptrElemFlag_bits.2.2.2)

/-! ## `Value.Elem` -/

/-- `w.Elem()` of a `reflPtr` for a non-nil `p`: a `reflElem`. -/
theorem Value.wp_Elem_reflPtr [HasExt reflectExt] (w : Value) (T : go.GoType) [go.NotLayoutModelled T] (p : Loc)
    (k : Nat)
    (h : reflPtr w T p) (hk : go.kindOf (_root_.Perennial.underlying T) = some k)
    (hp : p ≠ null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"Elem")) (Val #()))
    {{ (e : Value), RET #e; ⌜reflElem e T p⌝ }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  iintro %Φ #Hinit HΦ
  wp_apply reflect.Value.wp_Elem.1 w T k p hk (by rw [h]) (by rw [h])
    (by rw [hf]; exact ptrFlag_bits.1) (by rw [hf]; exact ptrFlag_bits.2.2.2.2.2.2.2.2)
  rw [ite_eq_right hp, hf, elemOfPtr_flag k (kindOf_lt hk)]
  iapply HΦ
  ipureintro
  exact ⟨k, hk, rfl⟩

/-- `w.Elem()` of a `reflPtr` for a nil `p`: the zero `Value`. -/
theorem Value.wp_Elem_reflPtr_nil [HasExt reflectExt] (w : Value) (T : go.GoType) [go.NotLayoutModelled T]
    (k : Nat)
    (h : reflPtr w T null) (hk : go.kindOf (_root_.Perennial.underlying T) = some k) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"Elem")) (Val #()))
    {{ RET #(_root_.Perennial.zero_val reflect.Value); True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  have h := (reflect.Value.wp_Elem : reflect.Value.Elem.spec (GF := GF) (hG := hG)).1 w T k null hk (by rw [h]) (by rw [h])
    (by rw [hf]; exact ptrFlag_bits.1) (by rw [hf]; exact ptrFlag_bits.2.2.2.2.2.2.2.2)
  rwa [ite_eq_left rfl] at h

/-! ## `Value.IsNil` -/

/-- `w.IsNil()` of a `reflPtr`: whether `p` is nil. -/
theorem Value.wp_IsNil_reflPtr [HasExt reflectExt] (w : Value) (T : go.GoType) (p : Loc) (h : reflPtr w T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (w @!! Value.ty @!! go!"IsNil")) (Val #()))
    {{ RET #(decide (p = null)); True }} := by
  have hf : w.flag' = W64 22 := by rw [h]
  exact (reflect.Value.wp_IsNil : reflect.Value.IsNil.spec (GF := GF) (hG := hG)).1 w (t := go.PointerType T) (e := T) p
    (by rw [hf]; exact ptrFlag_bits.1) (by rw [hf]; exact ptrFlag_bits.2.2.2.2.2.2.1) (by rw [h])

/-- `v.IsNil()` of a `reflElem` of a slice variable `p`: whether the slice `*p` is nil. -/
theorem Value.wp_IsNil_reflElem_slice [HasExt reflectExt] (v : Value) (T : go.GoType) (p : Loc) (dq : DFrac)
    (s : GoSlice) (h : reflElem v (go.SliceType T) p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ p ↦{dq} s }}
      (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #()))
    {{ RET #(decide (s = slice.nil)); p ↦{dq} s }} := by
  obtain ⟨k, hk, hv⟩ := h
  have hk23 : k = 23 := by
    have : go.kindOf (go.SliceType T) = some 23 := by simp [go.kindOf]
    rw [show _root_.Perennial.underlying (go.SliceType T) = go.SliceType T from
      go.is_underlying, this] at hk
    cases hk; rfl
  subst hk23
  have hf : v.flag' = W64 23 ||| W64 128 ||| W64 256 := by rw [hv]; rfl
  exact (reflect.Value.wp_IsNil : reflect.Value.IsNil.spec (GF := GF) (hG := hG)).2.1 v (t := go.SliceType T) (e := T) p dq s
    (by rw [hf]; exact (elemFlag_bits 23 (by omega)).1) (by rw [hv])

/-- `v.IsNil()` of a `reflElem` of a pointer variable `q : **T` holding `p` (`Elem()` of a
`reflPtr` of a `**T`, or `Index(i)` of a slice of `*T`): whether `p` is nil. -/
theorem Value.wp_IsNil_reflElem_ptr [HasExt reflectExt] (v : Value) (T : go.GoType) (q : Loc)
    (dq : DFrac) (p : Loc) (h : reflElem v (go.PointerType T) q) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} p }}
      (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #()))
    {{ RET #(decide (p = null)); q ↦{dq} p }} := by
  have hv := reflElem_ptr_eq h
  exact (reflect.Value.wp_IsNil : reflect.Value.IsNil.spec (GF := GF) (hG := hG)).2.2.2.1 v
    (t := go.PointerType T) (e := T) q dq p (by rw [hv]; exact ptrElemFlag_bits.1)
    (by rw [hv]; exact ptrElemFlag_bits.2.1) (by rw [hv]; exact ptrElemFlag_bits.2.2.2) (by rw [hv])

/-- `IsNil()` of the zero `Value`: Go's panic `&ValueError{"reflect.Value.IsNil", Invalid}`. -/
theorem Value.wp_IsNil_zero [HasExt reflectExt] (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.reflect ∗
      (∀ l : Loc, l ↦ ValueError.mk go!"reflect.Value.IsNil" (W64 0) -∗
        Φ (PanicV #(interface.mkOk (go.PointerType ValueError.ty) #l))) ⊢
      WP (App (Val ((_root_.Perennial.zero_val reflect.Value) @!! Value.ty @!! go!"IsNil"))
        (Val #())) {{ Φ }} := by
  have hf : (_root_.Perennial.zero_val reflect.Value).flag' &&& W64 31 = W64 0 := by
    rw [show (_root_.Perennial.zero_val reflect.Value).flag' = W64 0 from rfl]
    exact isNil_panic_kinds.2.2
  have h := (reflect.Value.wp_IsNil : reflect.Value.IsNil.spec (GF := GF) (hG := hG)).2.2.1
    (_root_.Perennial.zero_val reflect.Value) Φ (by rw [hf]; exact isNil_panic_kinds.1)
  rwa [hf] at h

/-- `v.IsNil()` of a `reflElem` of a struct variable: Go's panic
`&ValueError{"reflect.Value.IsNil", Struct}`. -/
theorem Value.wp_IsNil_reflElem_struct [HasExt reflectExt] (v : Value) (T : go.GoType) (p : Loc)
    (h : reflElem v T p) (hk : go.kindOf (_root_.Perennial.underlying T) = some 25)
    (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.reflect ∗
      (∀ l : Loc, l ↦ ValueError.mk go!"reflect.Value.IsNil" (W64 25) -∗
        Φ (PanicV #(interface.mkOk (go.PointerType ValueError.ty) #l))) ⊢
      WP (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #())) {{ Φ }} := by
  obtain ⟨k, hk', hv⟩ := h
  rw [hk] at hk'
  cases hk'
  have hf : v.flag' &&& W64 31 = W64 25 := by
    rw [show v.flag' = W64 25 ||| W64 128 ||| W64 256 by rw [hv]; rfl]
    exact (elemFlag_bits 25 (by omega)).1
  have h := (reflect.Value.wp_IsNil : reflect.Value.IsNil.spec (GF := GF) (hG := hG)).2.2.1 v Φ
    (by rw [hf]; exact isNil_panic_kinds.2.1)
  rwa [hf] at h

/-- `w.IsNil()` of the `Value` that `ValueOf` returns for a struct value that is not direct
(`wp_ValueOf_struct_indirect`): Go's panic `&ValueError{"reflect.Value.IsNil", Struct}`. -/
theorem Value.wp_IsNil_struct_value [HasExt reflectExt] (t : go.GoType) (q : Loc) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.reflect ∗
      (∀ l : Loc, l ↦ ValueError.mk go!"reflect.Value.IsNil" (W64 25) -∗
        Φ (PanicV #(interface.mkOk (go.PointerType ValueError.ty) #l))) ⊢
      WP (App (Val ((Value.mk (go.tok t) (interface.mkOk (go.PointerType t) #q)
        (W64 25 ||| W64 128)) @!! Value.ty @!! go!"IsNil")) (Val #())) {{ Φ }} := by
  have hf : (Value.mk (go.tok t) (interface.mkOk (go.PointerType t) #q)
      (W64 25 ||| W64 128)).flag' &&& W64 31 = W64 25 := by
    show (W64 25 ||| W64 128) &&& W64 31 = W64 25
    decide
  have h := (reflect.Value.wp_IsNil : reflect.Value.IsNil.spec (GF := GF) (hG := hG)).2.2.1
    (Value.mk (go.tok t) (interface.mkOk (go.PointerType t) #q) (W64 25 ||| W64 128)) Φ
    (by rw [hf]; exact isNil_panic_kinds.2.1)
  rwa [hf] at h

/-! ## `Value.Set` -/

/-- `v.Set(x)` of a `reflElem` of a pointer variable `q : **T`, for a defined type `T` without
type arguments, and `x` a `reflPtr` of `p : *T` (as `ValueOf(any(p))` and `New` return): `*q = p`. -/
theorem Value.wp_Set_reflElem_ptr [HasExt reflectExt] (v : Value) (T : go.GoType) (q : Loc)
    (w p : Loc) (x : Value) (h : reflElem v (go.PointerType T) q) (hx : reflPtr x T p)
    (hT : go.identByName (go.PointerType T) = true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦ w }}
      (App (Val (v @!! Value.ty @!! go!"Set")) (Val #x))
    {{ RET #(); q ↦ p }} := by
  have hv := reflElem_ptr_eq h
  subst hv
  have hrepr : ⊢ reflect.valueOfRepr (GF := GF) x (go.PointerType T) 22 p := by
    unfold valueOfRepr
    ileft
    ipureintro
    refine ⟨⟨1, ?_⟩, hx⟩
    exact directIfaceN_of_kind (u := go.PointerType T) (k := 22) 0 (by simp [go.kindOf])
      (by omega) (by omega)
  iintro %Φ ⟨#Hinit, Hq⟩ HΦ
  ihave Hx := hrepr
  ihave ⟨%hro, Hx⟩ := valueOfRepr_holds (k := 22)
    (by rw [show _root_.Perennial.underlying (go.PointerType T) = go.PointerType T from
      go.is_underlying]; simp [go.kindOf]) x p $$ Hx
  wp_apply (reflect.Value.wp_Set : reflect.Value.Set.spec (GF := GF) (hG := hG))
    (kT := 22) (l := q) (w := w) (y := p) (xv := x) (dq := DFrac.own 1)
    (by simp [go.kindOf]) (by simp [go.isInterfaceType]) (by simp [go.isUntypedNil]) (Or.inl hT)
    $$ [$Hinit $Hq $Hx] as ⟨Hq, -⟩
  · ipureintro; exact hro
  iapply HΦ
  iexact Hq

/-- `v.Set(x)` of a `reflElem` of a slice variable `q : *[]E`, for an unnamed slice type `[]E` of
an element type `E` that `go.identByName` holds of (`[]*Member`: `Elem()` of a `reflPtr` of a
`*[]E`), and `x` the indirect `Value` holding `any(p)` for a variable `p` holding a slice `s` (as
`MakeSlice` and `Zero` of `[]E` return it): `*q = s`. -/
theorem Value.wp_Set_reflElem_slice [HasExt reflectExt] (v : Value) (E : go.GoType) (q p : Loc)
    (s0 s : GoSlice) (h : reflElem v (go.SliceType E) q) (hE : go.identByName E = true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦ s0 ∗ p ↦ s }}
      (App (Val (v @!! Value.ty @!! go!"Set"))
        (Val #(Value.mk (go.tok (go.SliceType E)) (interface.mkOk (go.PointerType (go.SliceType E)) #p)
          (W64 23 ||| W64 128))))
    {{ RET #(); q ↦ s }} := by
  have hk : go.kindOf (go.SliceType E) = some 23 := by simp [go.kindOf]
  have hv : v = Value.mk (go.tok (go.SliceType E))
      (interface.mkOk (go.PointerType (go.SliceType E)) #q) (W64 23 ||| W64 128 ||| W64 256) := by
    obtain ⟨k, hk', hv⟩ := h
    rw [show _root_.Perennial.underlying (go.SliceType E) = go.SliceType E from
      go.is_underlying, hk] at hk'
    cases hk'
    exact hv
  subst hv
  iintro %Φ ⟨#Hinit, Hq, Hp⟩ HΦ
  ihave Hx : reflect.valueOfRepr (GF := GF)
      (Value.mk (go.tok (go.SliceType E)) (interface.mkOk (go.PointerType (go.SliceType E)) #p)
        (W64 23 ||| W64 128)) (go.SliceType E) 23 s $$ [Hp]
  · unfold valueOfRepr
    iright
    iexists p
    iframe
    ipureintro
    refine ⟨⟨1, ?_⟩, rfl⟩
    exact directIfaceN_of_kind (u := go.SliceType E) (k := 23) 0 hk (by omega) (by omega)
  ihave ⟨%hro, Hx⟩ := valueOfRepr_holds (k := 23)
    (by rw [show _root_.Perennial.underlying (go.SliceType E) = go.SliceType E from
      go.is_underlying]; exact hk) _ s $$ Hx
  wp_apply (reflect.Value.wp_Set : reflect.Value.Set.spec (GF := GF) (hG := hG))
    (kT := 23) (l := q) (w := s0) (y := s)
    (xv := Value.mk (go.tok (go.SliceType E)) (interface.mkOk (go.PointerType (go.SliceType E)) #p)
      (W64 23 ||| W64 128)) (dq := DFrac.own 1)
    (by simp [go.kindOf]) (by simp [go.isInterfaceType]) (by simp [go.isUntypedNil])
    (Or.inr ⟨E, rfl, hE⟩)
    $$ [$Hinit $Hq $Hx] as ⟨Hq, -⟩
  · ipureintro; exact hro
  iapply HΦ
  iexact Hq

/-! ## `Type.Elem` and `Type.Kind`, through the interface `reflect.Type` -/

/-- `rt.Elem()` of the `Type` of an array, channel, map, pointer or slice type `T`: the `Type` of
its element type `e`. -/
theorem Type.wp_Elem [HasExt reflectExt] (rt : Type') (T e : go.GoType) {u : go.GoType} [T ↓u u]
    (h : reflType rt T) (he : go.typeQuery .elem T 0 = some #(go.tok e)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (Val (GoInstruction (MethodResolve Type'.ty go!"Elem"))) (Val #rt)) (Val #()))
    {{ (et : Type'), RET #et; ⌜reflType et e⌝ }} := by
  subst h
  iintro %Φ #Hinit HΦ
  wp_pures
  unfold go.tok
  wp_apply reflect.rtype.wp_Elem e null he $$ [$Hinit]
  iapply HΦ
  ipureintro
  rfl

theorem Type.wp_Elem_slice [HasExt reflectExt] (rt : Type') (T : go.GoType) (h : reflType rt (go.SliceType T)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (Val (GoInstruction (MethodResolve Type'.ty go!"Elem"))) (Val #rt)) (Val #()))
    {{ (et : Type'), RET #et; ⌜reflType et T⌝ }} :=
  Type.wp_Elem rt (go.SliceType T) T h (by simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled])

theorem Type.wp_Elem_pointer [HasExt reflectExt] (rt : Type') (T : go.GoType) (h : reflType rt (go.PointerType T)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (Val (GoInstruction (MethodResolve Type'.ty go!"Elem"))) (Val #rt)) (Val #()))
    {{ (et : Type'), RET #et; ⌜reflType et T⌝ }} :=
  Type.wp_Elem rt (go.PointerType T) T h (by simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled])

/-- `rt.Kind()` of the `Type` of `T`: `T`'s kind. -/
theorem Type.wp_Kind [HasExt reflectExt] (rt : Type') (T : go.GoType) {u : go.GoType} [T ↓u u] [go.NotLayoutModelled T]
    (k : Nat)
    (h : reflType rt T) (hk : go.kindOf u = some k) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (Val (GoInstruction (MethodResolve Type'.ty go!"Kind"))) (Val #rt)) (Val #()))
    {{ RET #(W64 k); True }} := by
  subst h
  iintro %Φ #Hinit HΦ
  wp_pures
  unfold go.tok
  wp_apply reflect.rtype.wp_Kind k null hk $$ [$Hinit]
  iapply HΦ
  itrivial

/-- `PointerTo(rt)` of the `Type` of `T`: the `Type` of `*T`. -/
theorem wp_PointerTo_reflType [HasExt reflectExt] (rt : Type') (T : go.GoType) (h : reflType rt T) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! PointerTo)) (Val #rt))
    {{ (pt : Type'), RET #pt; ⌜reflType pt (go.PointerType T)⌝ }} := by
  subst h
  iintro %Φ #Hinit HΦ
  wp_apply reflect.wp_PointerTo T $$ [$Hinit]
  iapply HΦ
  ipureintro
  rfl

/-- `PtrTo(rt)` of the `Type` of `T`: the `Type` of `*T`. -/
theorem wp_PtrTo_reflType [HasExt reflectExt] (rt : Type') (T : go.GoType) (h : reflType rt T) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! PtrTo)) (Val #rt))
    {{ (pt : Type'), RET #pt; ⌜reflType pt (go.PointerType T)⌝ }} := by
  subst h
  iintro %Φ #Hinit HΦ
  wp_apply reflect.wp_PtrTo T $$ [$Hinit]
  iapply HΦ
  ipureintro
  rfl

/-- `v.Addr()` of a `reflElem` of `T` at `p`: the `reflPtr` of `T` at `p`. -/
theorem Value.wp_Addr_reflElem [HasExt reflectExt] (v : Value) (T : go.GoType) (p : Loc)
    (h : reflElem v T p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"Addr")) (Val #()))
    {{ (w : Value), RET #w; ⌜reflPtr w T p⌝ }} := by
  obtain ⟨k, hk, rfl⟩ := h
  have hbits := elemFlag_bits k (kindOf_lt hk)
  iintro %Φ #Hinit HΦ
  wp_apply reflect.Value.wp_Addr (T := T) _ rfl hbits.2.2.1 $$ [$Hinit]
  iapply HΦ
  ipureintro
  simp only [reflPtr, hbits.2.2.2.2.1]
  rw [show W64 0 ||| W64 22 = W64 22 by decide]

/-! ## `Kind.String` -/

/-- `Pointer.String()`: `"ptr"`. -/
theorem Kind.wp_String_pointer :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val ((W64 22 : w64) @!! Kind.ty @!! go!"String")) (Val #()))
    {{ RET #(go!"ptr"); True }} :=
  (reflect.Kind.wp_String : reflect.Kind.String.spec (GF := GF) (hG := hG)) (W64 22) _ rfl

/-- `Struct.String()`: `"struct"`. -/
theorem Kind.wp_String_struct :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val ((W64 25 : w64) @!! Kind.ty @!! go!"String")) (Val #()))
    {{ RET #(go!"struct"); True }} :=
  (reflect.Kind.wp_String : reflect.Kind.String.spec (GF := GF) (hG := hG)) (W64 25) _ rfl

end results

end reflect

end Perennial
