/- Formatted integer input from a ScanState delivering single-byte runes. -/
module

public import Perennial.Proof.math.big.ScanInteger
public import Perennial.Spec.math.big.byteReader__ReadByte
public import Perennial.Spec.math.big.byteReader__UnreadByte
public import Perennial.Spec.errors.New

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def verbBase (verb : w32) : Option w64 :=
  if verb = W32 98 then some (W64 2)
  else if verb = W32 111 then some (W64 8)
  else if verb = W32 100 then some (W64 10)
  else if verb = W32 88 ∨ verb = W32 120 then some (W64 16)
  else if verb = W32 118 ∨ verb = W32 115 then some (W64 0)
  else none

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def runeResult (S : Nat → IProp GF) (bs : List w8) (eof : Loc) (i : Nat)
    (ch : w32) (size : w64) (err : GoInterface) : IProp GF :=
  iprop((⌜bs[i]? = some (W8 (sint.Z ch)) ∧ size = W64 1 ∧ err = interface.nil⌝ ∗ S (i+1)) ∨
        (⌜i = bs.length ∧ err = interface.ok (endOfInput eof)⌝ ∗ S i))

abbrev runeStream (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8) (eof : Loc) : Prop :=
  (∀ (i : Nat),
    {{ S i }}
      (App (Val #(methods r.ty go!"ReadRune" r.v)) (Val #()))
    {{ (ch : w32) (size : w64) (err : GoInterface), RET (PairV (PairV #ch #size) #err);
        runeResult S bs eof i ch size err }}) ∧
  (∀ (i : Nat),
    {{ S (i+1) }}
      (App (Val #(methods r.ty go!"UnreadRune" r.v)) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = interface.nil⌝ ∗ S i }})

variable [package_sem : math.big.Assumptions]

omit package_sem in
theorem rune_scanner
    (read : byteReader.ReadByte.spec (GF := GF) (hG := hG))
    (unread : byteReader.UnreadByte.spec (GF := GF) (hG := hG))
    (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8) (eof : Loc)
    (stream : runeStream (hG := hG) r S bs eof) :
    isPkgInit (PROP := IProp GF) pkg_id.math.big ⊢
      scanner ⟨byteReader.ty,#(byteReader.mk (interface.ok r))⟩ S bs (endOfInput eof) := by
  iintro #Hpkg
  unfold scanner
  isplit
  · imodintro
    iintro %i %Φ
    imodintro
    iintro HS HΦ
    wp_apply read r (S i) (runeResult S bs eof i) (stream.1 i) $$ [$HS]
      as %b %err ⟨%ch,%size,%e,Hr,%hb⟩
    iapply HΦ
    iunfold runeResult at Hr
    icases Hr with (⟨%ok,HS⟩ | ⟨%end',HS⟩)
    · ileft; iframe; ipureintro; rw [hb.1]
      exact ⟨ok.1,by simpa [ok.2.1,ok.2.2] using hb.2⟩
    iright; iframe; ipureintro
    exact ⟨end'.1,by simpa [end'.2] using hb.2⟩
  imodintro
  iintro %i %Φ
  imodintro
  iintro HS HΦ
  wp_apply unread r (S (i+1)) (fun err => iprop(⌜err = interface.nil⌝ ∗ S i)) (stream.2 i)
    $$ [$HS] as %err ⟨%he,HS⟩
  subst err
  iapply HΦ; iframe

def verbResult (p : Loc) (x : Int) (verb : w32) (bs : List w8) (S : Nat → IProp GF)
    (err : GoInterface) : IProp GF :=
  match verbBase verb with
  | none => iprop(ownInt p x ∗ S 0 ∗ ⌜err ≠ interface.nil⌝)
  | some base =>
    let m := parseNumber (sint.nat base) bs
    iprop(S m.used ∗ parseState p (if m.valid then some m.value else none) ∗
      ⌜err = interface.nil ↔ m.valid = true⌝)

theorem wp_Scan {allowed : Nat → Prop}
    (scan : scanInteger (GF := GF) (hG := hG) allowed)
    (read : byteReader.ReadByte.spec (GF := GF) (hG := hG))
    (unread : byteReader.UnreadByte.spec (GF := GF) (hG := hG))
    (newError : errors.New.spec (GF := GF) (hG := hG))
    (p : Loc) (x : Int) (verb : w32) (r : GoInterfaceOk) (P : IProp GF) (S : Nat → IProp GF)
    (bs : List w8) (eof : Loc) (len : bs.length < 2^63)
    (okBase : ∀ b, verbBase verb = some b → allowed (parseNumber (sint.nat b) bs).base)
    (space : {{ P }} (App (Val #(methods r.ty go!"SkipSpace" r.v)) (Val #())) {{ RET #(); S 0 }})
    (stream : runeStream (hG := hG) r S bs eof) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ globalAddr io.EOF ↦□ interface.ok (endOfInput eof) ∗
        ownInt p x ∗ P }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Scan"))
        (Val #(interface.ok r))) (Val #verb))
    {{ (err : GoInterface), RET #err; verbResult p x verb bs S err }} := by
  wp_start as ⟨#Heof,Hp,HP⟩
  wp_auto
  wp_apply space $$ [$HP] as HS
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(
    (⌜ret = executeVal⌝ ∗ ∃ b : w64, base_ptr ↦ b ∗
      ⌜verbBase verb = some b ∧ validBase b⌝ ∗ «$res0_ptr» ↦ zero_val GoInterface) ∨
    (⌜ret = returnVal #() ∧ verbBase verb = none⌝ ∗
      ∃ e : GoInterfaceOk, «$res0_ptr» ↦ interface.ok e)))) $$ [base «$res0»]
  · repeat' wp_if_destruct
    all_goals first
      | (ileft; isplitr; · itrivial
         iexists _; iframe; ipureintro; unfold validBase; decide)
      | (wp_apply newError _ as %e ⟨-,-⟩
         iright; isplitr; · ipureintro; simp [verbBase]; grind
         iexists e; iframe)
  iintro %ret (⟨%he,%b,base,%hb,Hret⟩ | ⟨%he,%e,Hret⟩)
  · subst ret
    wp_auto
    ihave #Hscan := rune_scanner read unread r S bs eof stream $$ Hpkg
    wp_apply scan p x ⟨byteReader.ty,#(byteReader.mk (interface.ok r))⟩ S bs (endOfInput eof) b hb.2 len (okBase b hb.1)
      $$ [$Heof $Hscan $HS $Hp] as %err ⟨HS,Hp,%ok⟩
    iapply HΦ
    simp only [verbResult,hb.1]; iframe; ipureintro; exact ok
  rw [he.1]; wp_auto
  iapply HΦ
  simp only [verbResult,he.2]; iframe; ipureintro; simp

end Perennial.math.big
