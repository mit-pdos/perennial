/-
`reflect.Value.Elem` of an interface that holds a printable value, which `getField` and `printValue`
call: a readable form of `reflect.Value.Elem.spec`'s two cases (what the interface holds is in its
data word, or in a variable).
-/
module

public import Perennial.Proof.fmt.ValueTreeLemmas
public import Perennial.Spec.reflect.Value__Elem

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section elem
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem fmt.wp_Elem_iface (wp_Elem : reflect.Value.Elem.spec (GF := GF) (hG := hG))
    (v : reflect.Value) {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
    {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [IntoValTyped (GF := GF) Y T]
    (q : Loc) (dq : DFrac) (y : Y) {ro : w64} {T' : go.GoType} (X : GoVal (GF := GF) T') (n : Nat)
    (d : Bool) (t : Tree) (R : IProp GF) (hy : (#y : val) = #(interface.mkOk T' #X.x))
    (hni : go.isInterfaceType (_root_.Perennial.underlying T') = false)
    (hd : reflect.directIfaceN n T' = some d) (h : HoldsTree ro T' X t R)
    (hptr : v.ptr' = interface.mkOk (go.PointerType T) #q) (hk : v.flag' &&& W64 31 = W64 20) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} y }}
      (App (Val (v @!! reflect.Value.ty @!! go!"Elem")) (Val #()))
    {{ (w : reflect.Value), RET #w;
        ⌜w.flag' &&& W64 96 = reflect.flagRo v.flag' ∧ w.flag' ≠ W64 0⌝ ∗ q ↦{dq} y ∗
        w.holds T' (DFrac.own 1) X.x }} := by
  obtain ⟨k, hkind⟩ := h.kind
  have hkl := reflect.kindOf_lt hkind
  haveI := X.intoValTyped
  haveI : T' ↓u _root_.Perennial.underlying T' := ⟨rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := reflect.elemFlag_ro k hkl v.flag'
  have hpos : ∀ f : w64, f &&& W64 31 = W64 k → f ≠ W64 0 := by
    intro f hf h0
    rw [h0, show (W64 0 &&& W64 31 : w64) = W64 0 by decide] at hf
    exact (reflect.kindFlag_ne_zero k (reflect.kindOf_pos hkind) hkl).1 hf.symm
  iintro %Φ ⟨#Hpkg, Hq⟩ HΦ
  cases d
  · wp_apply (wp_Elem.2.2.2 v (T := T) (t := T') (u := _root_.Perennial.underlying T') k n X.x q dq y
      hy hkind hd hni hptr hk) $$ [$Hq] as %p ⟨Hq, Hp⟩
    iapply HΦ
    iframe Hq
    isplitr
    · ipureintro; exact ⟨b8, hpos _ b5⟩
    unfold reflect.Value.holds
    isplitr
    · ipureintro; exact ⟨rfl, ⟨k, hkind, b5⟩, b6⟩
    iright
    iexists p
    iframe Hp
    ipureintro
    exact ⟨b7, rfl⟩
  · wp_apply (wp_Elem.2.2.1 v (T := T) (t := T') (u := _root_.Perennial.underlying T') k n (#X.x) q dq y
      hy hkind hd hptr hk) $$ [$Hq] as Hq
    iapply HΦ
    iframe Hq
    isplitr
    · ipureintro; exact ⟨b4, hpos _ b1⟩
    unfold reflect.Value.holds
    isplitr
    · ipureintro; exact ⟨rfl, ⟨k, hkind, b1⟩, b2⟩
    ileft
    ipureintro
    exact ⟨⟨n, hd⟩, b3, rfl⟩

end elem

end Perennial
