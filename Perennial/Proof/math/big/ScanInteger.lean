/- Signed integer parsing over the finite byte scanner contract. -/
module

public import Perennial.Spec.strings.NewReader
public import Perennial.Spec.bytes.NewReader
public import Perennial.Spec.fmt.Errorf
public import Perennial.Proof.math.big.Parse
public import Perennial.Proof.math.big.SignedWords
public import Perennial.Spec.math.big.scanSign

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- The word-at-a-time scan path. Bases 2, 4 and 16 pack digits in reverse order. -/
def ordinaryRadix (b : Nat) : Prop := b ≠ 2 ∧ b ≠ 4 ∧ b ≠ 16

abbrev scanMagnitude (allowed : Nat → Prop) : Prop :=
  ∀ (z : GoSlice) (zs : List w64) (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8)
    (eof : GoInterfaceOk) (i : Nat) (base : w64), validBase base → bs.length < 2^63 →
    allowed (parseMagnitude (sint.nat base) (bs.drop i)).base →
    let m := parseMagnitude (sint.nat base) (bs.drop i)
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ globalAddr io.EOF ↦□ interface.ok eof ∗
        scanner r S bs eof ∗ S i ∗ z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) }}
      (App (App (App (Val (z @!! nat.ty @!! go!"scan")) (Val #(interface.ok r))) (Val #base))
        (Val #false))
    {{ (s : GoSlice) (err : GoInterface), RET (PairV (PairV (PairV #s #(W64 m.base)) #(W64 m.digits)) #err);
        S (i + m.used) ∗ ∃ ws : List w64, s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
        ⌜natNormalized ws ∧ natValue ws = m.value ∧ (err = interface.nil ↔ m.valid = true)⌝ }}

def parseState (p : Loc) (x : Option Int) : IProp GF :=
  match x with
  | some n => ownInt p n
  | none => iprop(∃ n : Int, signedInt p n)

abbrev scanInteger (allowed : Nat → Prop) : Prop :=
  ∀ (p : Loc) (x : Int) (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8)
    (eof : GoInterfaceOk) (base : w64), validBase base → bs.length < 2^63 →
    allowed (parseNumber (sint.nat base) bs).base →
    let m := parseNumber (sint.nat base) bs
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ globalAddr io.EOF ↦□ interface.ok eof ∗
        scanner r S bs eof ∗ S 0 ∗ ownInt p x }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"scan"))
        (Val #(interface.ok r))) (Val #base))
    {{ (err : GoInterface), RET (PairV (PairV #(if m.valid then p else null) #(W64 m.base)) #err);
        S m.used ∗ parseState p (if m.valid then some m.value else none) ∗
        ⌜err = interface.nil ↔ m.valid = true⌝ }}

variable {allowed : Nat → Prop}

theorem wp_scanInteger
    (sign : scanSign.spec (GF := GF) (hG := hG))
    (scan : scanMagnitude (GF := GF) (hG := hG) allowed) :
    scanInteger (GF := GF) (hG := hG) allowed := fun p x r S bs eof base valid len okBase => by
  wp_start as ⟨#Heof,#Hr,HS,Hp⟩
  wp_auto
  wp_apply sign r S bs eof 0 $$ [$Hr $HS] as %neg %err ⟨%hn,HS⟩
  rw [hn.1,hn.2,show bs[0]? = bs.head? by cases bs <;> rfl]
  by_cases empty : bs = []
  · subst bs
    simp only [List.head?_nil,parseNumber,Bool.false_eq_true,↓reduceIte]
    wp_auto
    iapply HΦ; iframe
    isplitl
    · simp only [parseState]; iexists x; iapply signed_of_own $$ Hp
    ipureintro; simp
  have present : bs.head? ≠ none := by simpa using empty
  rw [ite_eq_right present,parseNumber,ite_eq_right empty]
  iunfold ownInt at Hp
  icases Hp with ⟨%v,%ws,Hp,Hw,Hc,%hx,%nw,%nz⟩
  wp_auto
  wp_method_call
  wp_auto
  rw [show (if bs.head? = some (W8 45) ∨ bs.head? = some (W8 43) then 0+1 else 0) = signLength bs by rfl]
  wp_apply scan v.abs' ws r S bs eof (signLength bs) base valid len
    (by rw [parseNumber,ite_eq_right empty] at okBase; exact okBase)
    $$ [$Heof $Hr $HS $Hw $Hc] as %s %err' ⟨HS,%ss,Hs,Hsc,%ns,%vs,%ok⟩

  ihave %ls := ownSlice_len $$ Hs
  cases err' with
  | ok e =>
    have bad := mt ok.mpr (show GoInterface.ok e ≠ interface.nil by intro h; cases h)
    rw [ite_eq_right bad,ite_eq_right bad]
    dsimp only [parseMagnitude] at vs ⊢
    wp_auto
    iapply HΦ; iframe HS
    isplitl
    · simp only [parseState,signedInt]
      iexists (if v.neg' then -natValue ss else natValue ss),Int'.mk v.neg' s,ss
      iframe; ipureintro; exact ⟨rfl,ns⟩
    ipureintro; exact ok
  | nil =>
    have good := ok.mp rfl
    rw [ite_eq_left good,ite_eq_left good]
    dsimp only [parseMagnitude] at vs ⊢
    wp_auto
    wp_if_destruct
    · iapply HΦ; iframe HS
      isplitl
      · simp only [parseState,ownInt]
        iexists _,ss; iframe
        ipureintro
        refine ⟨?_,ns,?_⟩
        · simp [vs]
        intro h; rw [h] at ls; simp at ls; word
      ipureintro; exact ok
    iapply HΦ; iframe HS
    isplitl
    · simp only [parseState,ownInt]
      iexists _,ss; iframe
      ipureintro
      have empty : ss = [] := List.eq_nil_of_length_eq_zero (by word)
      refine ⟨?_,ns,fun _ => rfl⟩
      rw [← vs,empty]; simp [natValue]
    ipureintro; exact ok

def endOfInput (eof : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType errors.errorString.ty, #eof⟩

abbrev readInteger (allowed : Nat → Prop) : Prop :=
  ∀ (p : Loc) (x : Int) (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8)
    (eof : Loc) (base : w64), validBase base → bs.length < 2^63 →
    allowed (parseNumber (sint.nat base) bs).base →
    let n := parseInt (sint.nat base) bs
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ globalAddr io.EOF ↦□ interface.ok (endOfInput eof) ∗
        scanner r S bs (endOfInput eof) ∗ S 0 ∗ ownInt p x }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"setFromScanner"))
        (Val #(interface.ok r))) (Val #base))
    {{ RET (PairV #(if n.isSome then p else null) #n.isSome);
        parseState p n ∗ ∃ j : Nat, S j }}

theorem wp_readInteger (scan : scanInteger (GF := GF) (hG := hG) allowed) :
    readInteger (GF := GF) (hG := hG) allowed := fun p x r S bs eof base valid len okBase => by
  wp_start as ⟨#Heof,#Hr,HS,Hp⟩
  wp_auto
  wp_apply scan p x r S bs (endOfInput eof) base valid len okBase
    $$ [$Heof $Hr $HS $Hp] as %err ⟨HS,Hp,%ok⟩
  let m := parseNumber (sint.nat base) bs
  cases err with
  | ok e =>
    have bad : ¬m.valid = true := mt ok.mpr (by intro h; cases h)
    wp_auto
    simp only [parseInt,show (parseNumber (sint.nat base) bs).valid ≠ true from bad,
      false_and,↓reduceIte,Option.isSome_none,Bool.false_eq_true]
    iapply HΦ; iframe
  | nil =>
    have good : m.valid = true := ok.mp rfl
    wp_auto
    wp_apply wp_readByte r S bs (endOfInput eof) m.used $$ [$Hr $HS] as %c %err'
      (⟨%hc,HS⟩ | ⟨%he,HS⟩)
    · rw [hc.2]
      wp_auto
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hc.1
      have ne : (parseNumber (sint.nat base) bs).used ≠ bs.length := by
        change m.used ≠ bs.length; omega
      simp only [parseInt,ne,_root_.and_false,↓reduceIte,Option.isSome_none,Bool.false_eq_true]
      iapply HΦ; isplitl [Hp]
      · rw [ite_eq_left good]; simp only [parseState]
        iexists m.value; iapply signed_of_own $$ Hp
      iexists m.used+1; iframe
    rw [he.2]
    wp_auto
    have eq : parseInt (sint.nat base) bs = some m.value :=
      ite_eq_left (And.intro good he.1)
    rw [eq,ite_eq_left good]
    simp only [Option.isSome_some,↓reduceIte]
    iapply HΦ; iframe

theorem wp_setString
    (parse : readInteger (GF := GF) (hG := hG) allowed)
    (newReader : strings.NewReader.spec (GF := GF) (hG := hG))
    (read : strings.Reader.ReadByte.spec (GF := GF) (hG := hG))
    (unread : strings.Reader.UnreadByte.spec (GF := GF) (hG := hG))
    (p : Loc) (x : Int) (s : GoString) (base : w64) (valid : validBase base)
    (len : s.length < 2^63) (okBase : allowed (parseNumber (sint.nat base) s).base) :
    let n := parseInt (sint.nat base) s
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"SetString")) (Val #s)) (Val #base))
    {{ RET (PairV #(if n.isSome then p else null) #n.isSome); parseState p n }} := by
  wp_start as Hp
  wp_auto
  wp_apply newReader s as %r Hr
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave H := io.eof_of_init $$ Hio
  iunfold errors.newVar at H
  icases H with ⟨%eof,#Heof,-⟩
  rw [show interface.mkOk (go.GoType.PointerType errors.errorString.ty) #eof = interface.ok (endOfInput eof) by rfl]
  ihave #Hscan := string_scanner read unread r s (endOfInput eof) len $$ Heof
  wp_apply parse p x ⟨go.GoType.PointerType strings.Reader.ty,#r⟩ (stringCursor r s) s eof base valid len okBase
    $$ [Hp Hr] as ⟨Hp,-⟩
  · iframe Hp Hscan Heof
    unfold stringCursor; iframe; ipureintro; omega
  iapply HΦ; iframe

abbrev unmarshalText (allowed : Nat → Prop) : Prop :=
  ∀ (p : Loc) (x : Int) (s : GoSlice) (bs : List w8) (dq : DFrac),
    allowed (parseNumber 0 bs).base →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ s ↦*{dq} bs }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"UnmarshalText")) (Val #s))
    {{ (err : GoInterface), RET #err;
        parseState p (parseInt 0 bs) ∗ s ↦*{dq} bs ∗ ⌜err = interface.nil ↔ (parseInt 0 bs).isSome⌝ }}

theorem wp_unmarshalText
    (parse : readInteger (GF := GF) (hG := hG) allowed)
    (newReader : bytes.NewReader.spec (GF := GF) (hG := hG))
    (read : bytes.Reader.ReadByte.spec (GF := GF) (hG := hG))
    (unread : bytes.Reader.UnreadByte.spec (GF := GF) (hG := hG))
    (errorf : fmt.Errorf.spec_bytes (GF := GF) (hG := hG)) :
    unmarshalText (GF := GF) (hG := hG) allowed := fun p x s bs dq okBase => by
  wp_start as ⟨Hp,Hs⟩
  ihave %ls := ownSlice_len $$ Hs
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave H := io.eof_of_init $$ Hio
  iunfold errors.newVar at H
  icases H with ⟨%eof,#Heof,-⟩
  rw [show interface.mkOk (go.GoType.PointerType errors.errorString.ty) #eof = interface.ok (endOfInput eof) by rfl]
  wp_auto
  wp_apply newReader s as %r Hr
  ihave #Hscan := slice_scanner read unread r s bs dq (endOfInput eof) $$ Heof
  wp_apply parse p x ⟨go.GoType.PointerType bytes.Reader.ty,#r⟩ (sliceCursor r s bs dq) bs eof (W64 0)
    (Or.inl rfl) (by word) okBase $$ [Hp Hr Hs] as ⟨Hp,%j,Hr⟩
  · iframe Hp Hscan Heof
    unfold sliceCursor; iframe; ipureintro; omega
  iunfold sliceCursor at Hr
  icases Hr with ⟨-,-,Hs⟩
  cases h : parseInt 0 bs with
  | some n =>
    simp only [Option.isSome_some,Bool.not_true]
    wp_auto
    iapply HΦ; iframe; ipureintro; simp
  | none =>
    simp only [Option.isSome_none,Bool.not_false]
    wp_auto
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk (go.SliceType go.byte) #s]
    isplitr; · ipureintro; rfl
    iintro %sl ⟨Hsl,-⟩
    wp_apply errorf (fun _ => some (.bytes bs)) dq _ _ _ _ $$ [Hsl Hs] as %err ⟨-,HB,-⟩
    · iframe Hsl
      isplitl [Hs]
      · unfold fmt.bytesOwn
        iapply BigSepL.bigSepL_singleton.2
        unfold fmt.bytesArgOwn
        iexists (⟨go.SliceType go.byte,#s⟩ : GoInterfaceOk),s
        iframe; ipureintro; exact ⟨rfl,rfl,rfl⟩
      unfold fmt.argsOkB
      iright
      iexists [⟨W8 113,false⟩]
      isplitr; · ipureintro; rfl
      rw [fmt.argsOkAtB,fmt.argsOkAtB]; isplitl
      · unfold fmt.argOkAtB; iright; ipureintro; rfl
      itrivial
    iunfold fmt.bytesOwn at HB
    ihave HB := BigSepL.bigSepL_singleton.1 $$ HB
    iunfold fmt.bytesArgOwn at HB
    icases HB with ⟨%ii,%sl',%he,Hs⟩
    have eq : sl' = s := by
      obtain ⟨h1,h2,h3⟩ := he
      simp [interface.mkOk] at h1
      subst ii
      simp at h3
      exact go.intoVal_inj h3.symm
    subst sl'
    iapply HΦ; iframe; ipureintro; simp

theorem wp_unmarshalJSON (parse : unmarshalText (GF := GF) (hG := hG) allowed)
    (p : Loc) (x : Int) (s : GoSlice) (bs : List w8) (dq : DFrac)
    (okBase : allowed (parseNumber 0 bs).base) :
    let value := if bs = go!"null" then some x else parseInt 0 bs
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ s ↦*{dq} bs }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"UnmarshalJSON")) (Val #s))
    {{ (err : GoInterface), RET #err;
        parseState p value ∗ s ↦*{dq} bs ∗ ⌜err = interface.nil ↔ value.isSome⌝ }} := by
  wp_start as ⟨Hp,Hs⟩
  wp_auto
  wp_apply wp_bytes_to_string s bs dq $$ Hs as Hs
  wp_if_destruct
  · iapply HΦ; iframe Hs
    simp only [parseState]
    iframe; ipureintro; simp
  wp_apply parse p x s bs dq okBase $$ [$Hp $Hs] as %err ⟨Hp,Hs,%ok⟩
  rw [ite_eq_right Hif]
  iapply HΦ; iframe; ipureintro; exact ok

end Perennial.math.big
