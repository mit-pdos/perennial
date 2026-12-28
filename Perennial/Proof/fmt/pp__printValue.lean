/-
The proof of `fmt.(*pp).printValue`.
-/
module

public import Perennial.Spec.fmt.pp__printValue
public import Perennial.Spec.fmt.pp__fmtBool
public import Perennial.Spec.fmt.pp__fmtInteger
public import Perennial.Spec.fmt.pp__fmtString
public import Perennial.Spec.reflect.Value__Kind
public import Perennial.Spec.reflect.Value__Bool
public import Perennial.Spec.reflect.Value__Int
public import Perennial.Spec.reflect.Value__Uint
public import Perennial.Spec.reflect.Value__String
public import Perennial.Spec.fmt.pp__handleMethods
public import Perennial.Spec.fmt.getField
public import Perennial.Spec.fmt.buffer__writeByte
public import Perennial.Spec.fmt.buffer__writeString
public import Perennial.Spec.reflect.Value__IsValid
public import Perennial.Spec.reflect.Value__CanInterface
public import Perennial.Spec.reflect.Value__Interface
public import Perennial.Spec.reflect.Value__NumField
public import Perennial.Spec.reflect.Value__Type
public import Perennial.Spec.reflect.Value__Len
public import Perennial.Spec.reflect.Value__Index
public import Perennial.Spec.reflect.Value__UnsafePointer
public import Perennial.Spec.reflect.rtype__Field
public import Perennial.Spec.internal.fmtsort.Sort
public import Perennial.Proof.fmt.PrintTreeLemmas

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

theorem fmt.pp.printValue.wp_proof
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
    (wp_Type : reflect.Value.Type.spec (GF := GF) (hG := hG))
    (wp_TField : reflect.rtype.Field.spec (GF := GF) (hG := hG))
    (wp_Len : reflect.Value.Len.spec (GF := GF) (hG := hG))
    (wp_Index : reflect.Value.Index.spec (GF := GF) (hG := hG))
    (wp_UnsafePointer : reflect.Value.UnsafePointer.spec (GF := GF) (hG := hG))
    (wp_Elem : reflect.Value.Elem.spec (GF := GF) (hG := hG))
    (wp_Sort : internal.fmtsort.Sort.spec (GF := GF) (hG := hG))
    (wp_compare : internal.fmtsort.compare.spec (GF := GF) (hG := hG)) :
    fmt.pp.printValue.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Bool
    intro T _ _ p q dq b v bs plus wid prec verb hind hv
    have hk := hind.2
    wp_start as ⟨Hp, Hq⟩
    iunfold isPrinter at Hp
    icases Hp with ⟨%x0, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_auto
    wp_apply wp_Kind
    rw [hk]
    wp_auto
    wp_apply (wp_Bool (T := T) v q dq b hind) $$ [$Hq] as Hq
    wp_apply (wp_fmtBool p interface.nil bs plus wid prec b verb hv) $$
      [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
    · unfold isPrinterA; iframe
    iapply HΦ
    iframe
  · -- Signed Int..Int64
    intro V _ _ T u _ _ p q dq x y _ v k bs md verb hni hnn heT hind hk hio
    have hfk := hind.2
    wp_start as ⟨Hp, Hq⟩
    iunfold isPrinter at Hp
    icases Hp with ⟨%x0, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_auto
    wp_apply wp_Kind
    have hk' := hk
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    rcases hk with hk | hk | hk | hk | hk <;>
    · rw [hfk, hk]
      wp_auto
      wp_apply (wp_Int (V := V) (T := T) (u := u) v q dq x y hni hnn heT hind hk') $$ [$Hq] as Hq
      simp only [signed]
      wp_apply (wp_fmtInteger p interface.nil bs md y true verb hio) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
      · unfold isPrinterA; iframe
      iapply HΦ
      iframe
  · -- Unsigned Uint..Uintptr
    intro V _ _ T u _ _ p q dq x y _ v k bs md verb hni hnn heT hind hk hio
    have hfk := hind.2
    wp_start as ⟨Hp, Hq⟩
    iunfold isPrinter at Hp
    icases Hp with ⟨%x0, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_auto
    wp_apply wp_Kind
    have hk' := hk
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk <;>
    · rw [hfk, hk]
      wp_auto
      wp_apply (wp_Uint (V := V) (T := T) (u := u) v q dq x y hni hnn heT hind hk') $$ [$Hq] as Hq
      simp only [unsigned]
      wp_apply (wp_fmtInteger p interface.nil bs md y false verb hio) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
      · unfold isPrinterA; iframe
      iapply HΦ
      iframe
  · -- String
    intro T _ _ p q dq s v bs plus wid prec verb hind hv hlen
    have hk := hind.2
    wp_start as ⟨Hp, Hq⟩
    iunfold isPrinter at Hp
    icases Hp with ⟨%x0, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_auto
    wp_apply wp_Kind
    rw [hk]
    wp_auto
    wp_apply (wp_String.1 (T := T) v q dq s hind) $$ [$Hq] as Hq
    wp_apply (wp_fmtString p interface.nil bs plus wid prec s verb hv hlen) $$
      [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as ⟨%o, %Ho, Hp⟩
    · unfold isPrinterA; iframe
    iapply HΦ
    iexists o
    iframe
    ipureintro
    exact Ho
  · -- a printable value
    intro T X t R p v dq bs plus n h hat hdir
    exact fmt.printTree wp_fmtBool wp_fmtInteger wp_fmtString wp_handleMethods wp_getField wp_writeByte wp_writeString
      wp_Kind wp_Bool wp_Int wp_Uint wp_String wp_IsValid wp_CanInterface
      wp_Interface wp_NumField wp_Type wp_TField wp_Len wp_Index wp_UnsafePointer wp_Elem wp_Sort
      wp_compare (sizeOf t + 1) X t R p v dq bs (W64 n) _ _ plus n rfl rfl hat hdir (Nat.lt_succ_self _) rfl h

end proof

end Perennial
