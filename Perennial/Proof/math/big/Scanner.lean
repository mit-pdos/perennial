/- Stateful contract for a finite, rewindable io.ByteScanner. -/
module

public import Perennial.Proof.math.big.Base
public import Perennial.Spec.strings.Reader__ReadByte
public import Perennial.Spec.strings.Reader__UnreadByte
public import Perennial.Spec.bytes.Reader__ReadByte
public import Perennial.Spec.bytes.Reader__UnreadByte

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def scanner (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8) (eof : GoInterfaceOk) : IProp GF :=
  iprop((□ ∀ i : Nat,
    {{ S i }}
      (App (Val #(methods r.ty go!"ReadByte" r.v)) (Val #()))
    {{ (b : w8) (err : GoInterface), RET (PairV #b #err);
        (⌜bs[i]? = some b ∧ err = interface.nil⌝ ∗ S (i+1)) ∨
        (⌜i = bs.length ∧ err = interface.ok eof⌝ ∗ S i) }}) ∗
    (□ ∀ i : Nat,
    {{ S (i+1) }}
      (App (Val #(methods r.ty go!"UnreadByte" r.v)) (Val #()))
    {{ RET #interface.nil; S i }}))

instance scanner_persistent (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8)
    (eof : GoInterfaceOk) : Persistent (scanner r S bs eof) := by
  unfold scanner; infer_instance

theorem wp_readByte (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8)
    (eof : GoInterfaceOk) (i : Nat) :
    {{ scanner r S bs eof ∗ S i }}
      (App (Val #(methods r.ty go!"ReadByte" r.v)) (Val #()))
    {{ (b : w8) (err : GoInterface), RET (PairV #b #err);
        (⌜bs[i]? = some b ∧ err = interface.nil⌝ ∗ S (i+1)) ∨
        (⌜i = bs.length ∧ err = interface.ok eof⌝ ∗ S i) }} := by
  unfold scanner
  iintro %Φ ⟨⟨#Hr,-⟩,HS⟩ HΦ
  iapply Hr $$ %i [HS] HΦ
  iexact HS

theorem wp_unreadByte (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8)
    (eof : GoInterfaceOk) (i : Nat) :
    {{ scanner r S bs eof ∗ S (i+1) }}
      (App (Val #(methods r.ty go!"UnreadByte" r.v)) (Val #()))
    {{ RET #interface.nil; S i }} := by
  unfold scanner
  iintro %Φ ⟨⟨-,#Hr⟩,HS⟩ HΦ
  iapply Hr $$ %i [HS] HΦ
  iexact HS

def stringCursor (p : Loc) (s : GoString) (i : Nat) : IProp GF :=
  iprop(⌜i ≤ s.length ∧ i < 2^63⌝ ∗ p ↦ strings.Reader.mk s (W64 i) (W64 (-1)))

def sliceCursor (p : Loc) (s : GoSlice) (bs : List w8) (dq : DFrac) (i : Nat) : IProp GF :=
  iprop(⌜i ≤ bs.length ∧ i < 2^63⌝ ∗ p ↦ bytes.Reader.mk s (W64 i) (W64 (-1)) ∗ s ↦*{dq} bs)

theorem string_scanner
    (read : strings.Reader.ReadByte.spec (GF := GF) (hG := hG))
    (unread : strings.Reader.UnreadByte.spec (GF := GF) (hG := hG))
    (p : Loc) (s : GoString) (eof : GoInterfaceOk) (len : s.length < 2^63) :
    (globalAddr io.EOF ↦□ interface.ok eof : IProp GF) ⊢
      scanner ⟨go.GoType.PointerType strings.Reader.ty, #p⟩
        (stringCursor p s) s eof := by
  iintro #Heof
  unfold scanner stringCursor
  isplit
  · imodintro
    iintro %i %Φ
    imodintro
    iintro ⟨%hi,Hp⟩ HΦ
    wp_apply read p s (W64 i) (W64 (-1)) (interface.ok eof) (by word)
      $$ [$Heof $Hp] as %b %err H
    iapply HΦ
    rw [show (W64 (i:Int)).toNat = i by word]
    by_cases lt : i < s.length
    · rw [ite_eq_left lt]
      icases H with ⟨Hp,%h⟩
      ileft
      rw [show W64 (i:Int) + W64 1 = W64 (↑(i+1):Int) by word]
      iframe; ipureintro; exact ⟨h,by omega⟩
    rw [ite_eq_right lt]
    icases H with ⟨Hp,%h⟩
    iright; iframe; ipureintro; exact ⟨⟨by omega,h.2⟩,hi⟩
  imodintro
  iintro %i %Φ
  imodintro
  iintro ⟨%hi,Hp⟩ HΦ
  wp_apply unread p s (W64 (↑(i+1):Int)) (W64 (-1)) $$ [$Hp] as %err H
  rw [ite_eq_right (by word),show W64 (↑(i+1):Int) - W64 1 = W64 (i:Int) by word]
  icases H with ⟨Hp,%he⟩
  subst err
  iapply HΦ; iframe; ipureintro; omega

theorem slice_scanner
    (read : bytes.Reader.ReadByte.spec (GF := GF) (hG := hG))
    (unread : bytes.Reader.UnreadByte.spec (GF := GF) (hG := hG))
    (p : Loc) (s : GoSlice) (bs : List w8) (dq : DFrac) (eof : GoInterfaceOk) :
    (globalAddr io.EOF ↦□ interface.ok eof : IProp GF) ⊢
      scanner ⟨go.GoType.PointerType bytes.Reader.ty, #p⟩
        (sliceCursor p s bs dq) bs eof := by
  iintro #Heof
  unfold scanner sliceCursor
  isplit
  · imodintro
    iintro %i %Φ
    imodintro
    iintro ⟨%hi,Hp,Hs⟩ HΦ
    ihave %len := ownSlice_len $$ Hs
    wp_apply read p s bs dq (W64 i) (W64 (-1)) (interface.ok eof) (by word)
      $$ [$Heof $Hs $Hp] as %b %err ⟨Hs,H⟩
    iapply HΦ
    rw [show (W64 (i:Int)).toNat = i by word]
    by_cases lt : i < bs.length
    · rw [ite_eq_left lt]
      icases H with ⟨Hp,%h⟩
      ileft
      rw [show W64 (i:Int) + W64 1 = W64 (↑(i+1):Int) by word]
      iframe; ipureintro; exact ⟨h,by word⟩
    rw [ite_eq_right lt]
    icases H with ⟨Hp,%h⟩
    iright; iframe; ipureintro; exact ⟨⟨by omega,h.2⟩,hi⟩
  imodintro
  iintro %i %Φ
  imodintro
  iintro ⟨%hi,Hp,Hs⟩ HΦ
  wp_apply unread p s (W64 (↑(i+1):Int)) (W64 (-1)) $$ [$Hp] as %err H
  rw [ite_eq_right (by word),show W64 (↑(i+1):Int) - W64 1 = W64 (i:Int) by word]
  icases H with ⟨Hp,%he⟩
  subst err
  iapply HΦ; iframe; ipureintro; omega

end Perennial.math.big
