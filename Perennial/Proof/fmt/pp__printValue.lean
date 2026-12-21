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
    (wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG))
    (wp_Bool : reflect.Value.Bool.spec (GF := GF) (hG := hG))
    (wp_Int : reflect.Value.Int.spec (GF := GF) (hG := hG))
    (wp_Uint : reflect.Value.Uint.spec (GF := GF) (hG := hG))
    (wp_String : reflect.Value.String.spec (GF := GF) (hG := hG)) :
    fmt.pp.printValue.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Bool
    intro T _ _ p q dq b v bs wid prec verb hind hv
    have hk := hind.2
    wp_start as ⟨Hp, Hq⟩
    iunfold isPrinter at Hp
    icases Hp with ⟨%x0, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_auto
    wp_method_call; wp_call; wp_auto
    wp_apply wp_Kind
    rw [hk]
    wp_auto
    wp_method_call; wp_call; wp_auto
    wp_apply (wp_Bool (T := T) v q dq b hind) $$ [$Hq] as Hq
    wp_apply (wp_fmtBool p interface.nil bs wid prec b verb hv) $$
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
    wp_method_call; wp_call; wp_auto
    wp_apply wp_Kind
    have hk' := hk
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    rcases hk with hk | hk | hk | hk | hk <;>
    · rw [hfk, hk]
      wp_auto
      wp_method_call; wp_call; wp_auto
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
    wp_method_call; wp_call; wp_auto
    wp_apply wp_Kind
    have hk' := hk
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk <;>
    · rw [hfk, hk]
      wp_auto
      wp_method_call; wp_call; wp_auto
      wp_apply (wp_Uint (V := V) (T := T) (u := u) v q dq x y hni hnn heT hind hk') $$ [$Hq] as Hq
      simp only [unsigned]
      wp_apply (wp_fmtInteger p interface.nil bs md y false verb hio) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
      · unfold isPrinterA; iframe
      iapply HΦ
      iframe
  · -- String
    intro T _ _ p q dq s v bs wid prec verb hind hv hlen
    have hk := hind.2
    wp_start as ⟨Hp, Hq⟩
    iunfold isPrinter at Hp
    icases Hp with ⟨%x0, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_auto
    wp_method_call; wp_call; wp_auto
    wp_apply wp_Kind
    rw [hk]
    wp_auto
    wp_method_call; wp_call; wp_auto
    wp_apply (wp_String.1 (T := T) v q dq s hind) $$ [$Hq] as Hq
    wp_apply (wp_fmtString p interface.nil bs wid prec s verb hv hlen) $$
      [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as ⟨%o, %Ho, Hp⟩
    · unfold isPrinterA; iframe
    iapply HΦ
    iexists o
    iframe
    ipureintro
    exact Ho

end proof

end Perennial
