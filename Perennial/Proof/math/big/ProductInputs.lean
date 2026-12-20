/-
The caller of a magnitude product can supply a scratch stack or request
a temporary one by passing nil. A separate input retains its capacity,
including the last address used by the alias test.
-/
module

public import Perennial.Proof.math.big.Binary

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def optionalStack (p : Loc) (n : w64) : IProp GF :=
  if p = null then iprop(True) else ownStack p n

def productOperand (d : Option DFrac) (x : GoSlice) (xs : List w64) : IProp GF :=
  match d with
  | none => iprop(True)
  | some dq => iprop(x ↦*{dq} xs ∗ ownSliceCap w64 x dq)

abbrev magnitudeMulAt (p : Loc) (n : w64) (z x y : GoSlice) (zs xs ys : List w64) (dx dy : Option DFrac) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand dx x xs ∗ productOperand dy y ys }}
      (App (App (App (Val (z @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p n ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ productOperand dx x xs ∗ productOperand dy y ys ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * natValue ys⌝ }}

abbrev magnitudeMul : Prop :=
  ∀ (p : Loc) (n : w64) (z x y : GoSlice) (zs xs ys : List w64) (dx dy : Option DFrac),
    sameInput dx z x zs xs → sameInput dy z y zs ys →
    magnitudeMulAt (GF := GF) (hG := hG) p n z x y zs xs ys dx dy

abbrev magnitudeSqrAt (p : Loc) (n : w64) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand dx x xs }}
      (App (App (Val (z @!! nat.ty @!! go!"sqr")) (Val #p)) (Val #x))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p n ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ productOperand dx x xs ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * natValue xs⌝ }}

abbrev magnitudeSqr : Prop :=
  ∀ (p : Loc) (n : w64) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac),
    sameInput dx z x zs xs →
    magnitudeSqrAt (GF := GF) (hG := hG) p n z x zs xs dx

abbrev signedMulAt (stk : Loc) (n : w64) (p q r : Loc) (x y : Int) (d : DFrac := .own 1) (e : DFrac := .own 1) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack stk n ∗ binaryInputs p q r x y d e }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"mul"))
        (Val #stk)) (Val #q)) (Val #r))
    {{ RET #(); optionalStack stk n ∗ ownInt p (x * y) ∗ keptInputs p q r x y d e }}

abbrev signedMul : Prop :=
  ∀ (stk : Loc) (n : w64) (p q r : Loc) (x y : Int),
    signedMulAt (GF := GF) (hG := hG) stk n p q r x y

end Perennial.math.big
