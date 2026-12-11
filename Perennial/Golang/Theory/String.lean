/-
Specs for the conversions between strings
and byte slices, which are implemented by the Go model
`github.com/mit-pdos/perennial/goose/model/strings` (proved in
`Perennial/Proof/github_com/mit_pdos/perennial/goose/model/strings.lean`),
and facts about the string order `go.GoStringLt`.
-/
module

public import Perennial.Golang.Defn.String
public import Perennial.Golang.Theory.Pre
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace go

/-! `GoStringLt` is a strict total order (Lean core's facts about `List.Lex`). -/

theorem goStringLt_irrefl (a : GoString) : ¬ GoStringLt a a :=
  List.lex_irrefl (r := fun (x y : w8) => uint.Z x < uint.Z y) (fun _ => Int.lt_irrefl _) a

theorem goStringLt_trans {a b c : GoString} (h1 : GoStringLt a b) (h2 : GoStringLt b c) :
    GoStringLt a c :=
  List.lex_trans (r := fun (x y : w8) => uint.Z x < uint.Z y) (fun h h' => Int.lt_trans h h') h1 h2

theorem goStringLt_asymm {a b : GoString} (h : GoStringLt a b) : ¬ GoStringLt b a :=
  List.lex_asymm (r := fun (x y : w8) => uint.Z x < uint.Z y) (fun h h' => Int.lt_asymm h h') h

/-- Go's `<` on strings is total. -/
theorem goStringLt_eq_of_not_lt {a b : GoString} (h1 : ¬ GoStringLt a b)
    (h2 : ¬ GoStringLt b a) : a = b :=
  List.lex_trichotomous (r := fun (x y : w8) => uint.Z x < uint.Z y) (fun x y a1 a2 => by
    apply BitVec.eq_of_toNat_eq
    simp only [uint.Z] at a1 a2
    omega) h2 h1

theorem goStringLt_cons_iff (x y : w8) (xs ys : GoString) :
    GoStringLt (x :: xs) (y :: ys) ↔ uint.Z x < uint.Z y ∨ (x = y ∧ GoStringLt xs ys) := by
  constructor
  · intro h; cases h with
    | cons h => exact Or.inr ⟨rfl, h⟩
    | rel h => exact Or.inl h
  · rintro (h | ⟨rfl, h⟩)
    · exact List.Lex.rel h
    · exact List.Lex.cons h

theorem goStringLt_nil_cons (x : w8) (xs : GoString) : GoStringLt [] (x :: xs) := List.Lex.nil

theorem goStringLt_not_nil (k : GoString) : ¬ GoStringLt k [] := by intro h; cases h

/-! `""` is the least string, a string is below its proper extensions, `k ++ "\x00"` is the
immediate successor of `k` (so a point interval `[k, k ++ "\x00")` holds `k` alone), and
`GoStringLe` is a total order: the complement of the converse of `GoStringLt`. -/

theorem goStringLt_nil_of_ne {k : GoString} (hk : k ≠ []) : GoStringLt [] k := by
  cases k with
  | nil => exact absurd rfl hk
  | cons x xs => exact goStringLt_nil_cons x xs

/-- A string is below its proper extensions. -/
theorem goStringLt_append (a b : GoString) (hb : b ≠ []) : GoStringLt a (a ++ b) := by
  induction a with
  | nil => exact goStringLt_nil_of_ne hb
  | cons x xs ih => exact List.Lex.cons ih

/-- A common prefix does not change the order. -/
theorem goStringLt_append_left_iff (p a b : GoString) :
    GoStringLt (p ++ a) (p ++ b) ↔ GoStringLt a b := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [List.cons_append, List.cons_append, goStringLt_cons_iff]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact absurd h (Int.lt_irrefl _)
      · exact ih.1 h
    · intro h; exact Or.inr ⟨rfl, ih.2 h⟩

/-- `k ++ "\x00"` is the immediate successor of `k`: a string above `k` is at least it. -/
theorem goStringLt_succ_le {k b : GoString} (h : GoStringLt k b) :
    GoStringLe (k ++ [W8 0]) b := by
  unfold GoStringLe
  induction k generalizing b with
  | nil =>
    cases h with
    | nil =>
      rename_i c bs
      by_cases hc : c = W8 0
      · subst hc
        cases bs with
        | nil => exact Or.inl rfl
        | cons d ds => exact Or.inr (List.Lex.cons List.Lex.nil)
      · right
        show List.Lex _ [W8 0] (c :: bs)
        apply List.Lex.rel
        have : uint.Z c ≠ 0 := by
          intro h0; apply hc; apply BitVec.eq_of_toNat_eq
          simp only [uint.Z] at h0; simp; omega
        have h1 : 0 ≤ uint.Z c := by simp [uint.Z]
        have h2 : uint.Z (W8 0) = 0 := by decide
        omega
  | cons x xs ih =>
    cases h with
    | cons h =>
      rcases ih h with e | h'
      · exact Or.inl (by rw [List.cons_append, e])
      · exact Or.inr (List.Lex.cons h')
    | rel h => exact Or.inr (List.Lex.rel h)

theorem succ_ne_nil (k : GoString) : k ++ [W8 0] ≠ [] := by simp

/-- `GoStringLe` is the complement of the converse of `GoStringLt`. -/
theorem goStringLe_iff_not_lt (a b : GoString) : GoStringLe a b ↔ ¬ GoStringLt b a := by
  unfold GoStringLe
  constructor
  · rintro (rfl | h)
    · exact goStringLt_irrefl a
    · exact goStringLt_asymm h
  · intro h
    by_cases h2 : GoStringLt a b
    · exact Or.inr h2
    · exact Or.inl (goStringLt_eq_of_not_lt h2 h)

theorem goStringLt_iff_not_le (a b : GoString) : GoStringLt a b ↔ ¬ GoStringLe b a := by
  rw [goStringLe_iff_not_lt, Classical.not_not]

theorem goStringLe_refl (a : GoString) : GoStringLe a a := Or.inl rfl

theorem goStringLe_of_lt {a b : GoString} (h : GoStringLt a b) : GoStringLe a b := Or.inr h

theorem goStringLe_trans {a b c : GoString} (h1 : GoStringLe a b) (h2 : GoStringLe b c) :
    GoStringLe a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (goStringLt_trans h1 h2)

theorem goStringLe_antisymm {a b : GoString} (h1 : GoStringLe a b) (h2 : GoStringLe b a) :
    a = b := by
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact absurd h2 (goStringLt_asymm h1)

theorem goStringLe_total (a b : GoString) : GoStringLe a b ∨ GoStringLe b a := by
  by_cases h : GoStringLt b a
  · exact Or.inr (Or.inr h)
  · exact Or.inl ((goStringLe_iff_not_lt a b).2 h)

theorem goStringLt_of_lt_of_le {a b c : GoString} (h1 : GoStringLt a b) (h2 : GoStringLe b c) :
    GoStringLt a c := by
  rcases h2 with rfl | h2
  · exact h1
  · exact goStringLt_trans h1 h2

theorem goStringLt_of_le_of_lt {a b c : GoString} (h1 : GoStringLe a b) (h2 : GoStringLt b c) :
    GoStringLt a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact goStringLt_trans h1 h2

/-- `""` is the least string. -/
theorem goStringLe_nil (k : GoString) : GoStringLe [] k := by
  cases k with
  | nil => exact Or.inl rfl
  | cons x xs => exact Or.inr (goStringLt_nil_cons x xs)

/-- A string is below `key ++ "\x00"` exactly when it is at most `key`. -/
theorem goStringLt_succ_iff (k key : GoString) :
    GoStringLt k (key ++ [W8 0]) ↔ GoStringLe k key := by
  constructor
  · intro h
    rw [goStringLe_iff_not_lt]
    intro hlt
    exact goStringLt_irrefl _ (goStringLt_of_lt_of_le h (goStringLt_succ_le hlt))
  · intro h
    exact goStringLt_of_le_of_lt h (goStringLt_append key [W8 0] (by simp))

/-- `k < b` exactly when `k ++ "\x00" ≤ b`. -/
theorem goStringLt_iff_succ_le (k b : GoString) :
    GoStringLt k b ↔ GoStringLe (k ++ [W8 0]) b :=
  ⟨goStringLt_succ_le, fun h => goStringLt_of_lt_of_le (goStringLt_append k [W8 0] (by simp)) h⟩

end go

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics] [go.StringSemantics]
variable {s : Stuckness} {E : CoPset}

open github_com.mit_pdos.perennial.goose.model.strings in
attribute [local instance] go.tagged_internal_inst in
theorem wp_string_to_bytes (str : GoString) {from_ to elem_type : go.GoType}
    [to ↓u go.SliceType elem_type] [elem_type ↓u go.byte] [from_ ↓u go.string] :
    {{ (True : IProp GF) }}
      (App (Val (GoInstruction (Convert from_ to))) (Val #str)) @ s; E
    {{ (sl : GoSlice), RET #sl; sl ↦* str ∗ ownSliceCap w8 sl (DFrac.own 1) }} := by
  iintro %Φ _ HΦ
  wp_pure
  wp_apply wp_StringToByteSlice str with %sl Hsl
  iapply HΦ $$ Hsl

open github_com.mit_pdos.perennial.goose.model.strings in
attribute [local instance] go.tagged_internal_inst in
theorem wp_bytes_to_string (sl : GoSlice) (str : GoString) (dq : DFrac)
    {from_ elem_type to : go.GoType}
    [from_ ↓u go.SliceType elem_type] [elem_type ↓u go.byte] [to ↓u go.string] :
    {{ (sl ↦*{dq} str : IProp GF) }}
      (App (Val (GoInstruction (Convert from_ to))) (Val #sl)) @ s; E
    {{ RET #str; sl ↦*{dq} str }} := by
  iintro %Φ Hsl HΦ
  wp_pure
  wp_apply wp_ByteSliceToString sl str dq $$ Hsl with Hsl
  iapply HΦ $$ Hsl

/-! ### The receipt cost of `string(b)`

The conversion of a byte slice to a string is a loop over its bytes (`ByteSliceToString`), five
counted steps a byte of which are pure instructions (`int(c)` twice, `+ 1`, the slice of
`byteStrings` and the string `+`): its specs below raise a persistent time receipt `⧖` by as much. -/

set_option hygiene false in
/-- Step (pure steps, loads, stores, allocations) to the next pure `Convert`, `GoOp`, `Slice` or
`GoZeroVal` instruction in evaluation position and take it with `wp_go_step_preceipt'`, raising the
persistent receipt `H : ⧖ m` (intuitionistic) to `⧖ (m + 1)`, still named `H`. -/
local macro "wp_tick_op" H:ident : tactic => `(tactic| (
  (try wp_expr_simp)
  repeat (
    fail_if_success wp_bind (App (Val (GoInstruction (Convert _ _))) (Val _))
    fail_if_success wp_bind (App (Val (GoInstruction (GoOp _ _))) (Val _))
    fail_if_success wp_bind (App (Val (GoInstruction (Slice _))) (Val _))
    fail_if_success wp_bind (App (Val (GoInstruction (GoZeroVal _))) (Val _))
    first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  first
    | wp_bind (App (Val (GoInstruction (Convert _ _))) (Val _))
    | wp_bind (App (Val (GoInstruction (GoOp _ _))) (Val _))
    | wp_bind (App (Val (GoInstruction (Slice _))) (Val _))
    | wp_bind (App (Val (GoInstruction (GoZeroVal _))) (Val _))
  iapply wp_go_step_preceipt'
  case hv => first | exact isPanic_intoVal _ | rfl
  isplitr
  · iexact $H:ident
  iclear $H:ident
  inext
  iintro - #$H:ident -
  try (iapply wp_value')))

open github_com.mit_pdos.perennial.goose.model.strings in
/-- `wp_ByteSliceToString` that also raises a persistent time receipt by five a byte, plus one.
It depends on Perennial modelling the conversion as a per-byte loop of counted steps, as Go does
O(n) work; if the model ever made it one primitive step, this proof fails at build time, never
silently. -/
theorem wp_ByteSliceToString_preceipt (sl : GoSlice) (str : GoString) (dq : DFrac) (m : Nat) :
    {{ (⧖ m ∗ sl ↦*{dq} str : IProp GF) }}
      (App (Val (@! ByteSliceToString)) (Val #sl)) @ s; E
    {{ RET #str; ⧖ (m + 5 * str.length + 1) ∗ sl ↦*{dq} str }} := by
  wp_start as ⟨#Hm, Hsl⟩
  wp_tick_op Hm
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave H : (∃ (i : w64) (c : w8),
      "i" ∷ i_ptr ↦ i ∗
      "c" ∷ c_ptr ↦ c ∗
      "s" ∷ s_ptr ↦ str.take (sint.nat i) ∗
      "#Hm" ∷ ⧖ (m + 1 + 5 * sint.nat i) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ str.length⌝ : IProp GF) $$ [s c i]
  · iexists (W64 0)
    iexists (zero_val w8)
    have h0 : sint.nat (W64 0) = 0 := rfl
    rw [h0, List.take_zero]
    iframe
    isplitr
    · iexact Hm
    ipureintro; word
  iclear Hm
  wp_for H
  wp_if_destruct
  · rw [ite_eq_left ⟨Hi.1, Hif⟩]
    have hc : sint.nat i < str.length := by word
    obtain ⟨c', Hc_lookup⟩ : ∃ c, str[sint.nat i]? = some c := ⟨_, List.getElem?_eq_getElem hc⟩
    wp_apply +noauto wp_load_slice_index (V := w8) (t := go.byte) sl (sint.Z i) str dq c' Hi.1
      $$ [Hsl] with Hsl
    · isplitl [Hsl]
      · iexact Hsl
      · ipureintro; exact Hc_lookup
    -- `int(c)`, `int(c)`, `+ 1`, then the slice of `byteStrings`
    wp_tick_op Hm
    wp_tick_op Hm
    wp_tick_op Hm
    wp_tick_op Hm
    dsimp only
    generalize hL : (W8 0 :: _ : GoString) = L
    have hfacts : L.length = 256 ∧ ∀ c : w8, (L.drop (uint.nat c)).take 1 = [c] := by
      subst hL; decide +kernel
    have h1 : sint.Z (W64 (uint.Z c')) = uint.Z c' := by word
    have h2 : sint.Z (W64 (uint.Z c') + W64 1) = uint.Z c' + 1 := by word
    rw [ite_eq_left (by rw [h1, h2, hfacts.1]; word),
      show sint.nat (W64 (uint.Z c') + W64 1) - sint.nat (W64 (uint.Z c')) = 1 by word,
      show sint.nat (W64 (uint.Z c')) = uint.nat c' by word, hfacts.2]
    -- the string `+`
    wp_tick_op Hm
    wp_auto
    wp_for_post
    iframe
    iexists (i + W64 1)
    iexists c'
    have hn : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    rw [hn, List.take_add_one, Hc_lookup]
    simp only [Option.toList_some]
    iframe
    isplitr
    · iapply (preceipt_mono ?_) $$ Hm
      omega
    ipureintro; word
  · have hi : sint.nat i = str.length := by word
    rw [hi, List.take_length]
    iapply HΦ
    iframe
    iapply (preceipt_mono ?_) $$ Hm
    omega

open github_com.mit_pdos.perennial.goose.model.strings in
attribute [local instance] go.tagged_internal_inst in
/-- `wp_bytes_to_string` (`string(b)` for a byte slice `b`) that also raises a persistent time
receipt by five a byte, plus two (`wp_ByteSliceToString_preceipt` and the conversion's own step).
It depends on Perennial modelling the conversion as a per-byte loop of counted steps, as Go does
O(n) work; if the model ever made it one primitive step, this proof fails at build time, never
silently. -/
theorem wp_bytes_to_string_preceipt (sl : GoSlice) (str : GoString) (dq : DFrac) (m : Nat)
    {from_ elem_type to : go.GoType}
    [from_ ↓u go.SliceType elem_type] [elem_type ↓u go.byte] [to ↓u go.string] :
    {{ (⧖ m ∗ sl ↦*{dq} str : IProp GF) }}
      (App (Val (GoInstruction (Convert from_ to))) (Val #sl)) @ s; E
    {{ RET #str; ⧖ (m + 5 * str.length + 2) ∗ sl ↦*{dq} str }} := by
  iintro %Φ ⟨#Hm, Hsl⟩ HΦ
  iapply wp_go_step_preceipt' _ _ _ Φ m (isPanic_intoVal _)
  isplitr
  · iexact Hm
  iclear Hm
  inext
  iintro - #Hm -
  wp_apply wp_ByteSliceToString_preceipt sl str dq (m + 1) $$ [Hsl] with ⟨#Hm', Hsl⟩
  · iframe; iexact Hm
  iapply HΦ
  iframe
  iapply (preceipt_mono ?_) $$ Hm'
  omega

/-- The postcondition of the body of a range loop: after the body ends normally or with
`continue`, the loop goes on with `P`; after `break`, `return`, a panic or `break l`/`continue l`
for another statement's label `l`, the loop ends with that outcome (`Φ executeVal` for
`break`). -/
def forRangePostcondition (P : IProp GF) (Φ : val → IProp GF) (bv : val) : IProp GF :=
  iprop((⌜bv = continueVal⌝ ∗ P) ∨
    (⌜bv = executeVal⌝ ∗ P) ∨
    (⌜bv = breakVal⌝ ∗ Φ executeVal) ∨
    (∃ v, ⌜bv = returnVal v⌝ ∗ Φ bv) ∨
    (∃ p, ⌜bv = PanicV p⌝ ∗ Φ bv) ∨
    (⌜isLabeledOutcome bv⌝ ∗ Φ bv))

theorem forRangePostcondition_do (P : IProp GF) (Φ : val → IProp GF) :
    P ⊢ forRangePostcondition P Φ executeVal := by
  iintro HP
  unfold forRangePostcondition
  iright; ileft
  iframe HP
  ipureintro; rfl

theorem forRangePostcondition_continue (P : IProp GF) (Φ : val → IProp GF) :
    P ⊢ forRangePostcondition P Φ continueVal := by
  iintro HP
  unfold forRangePostcondition
  ileft
  iframe HP
  ipureintro; rfl

theorem forRangePostcondition_break (P : IProp GF) (Φ : val → IProp GF) :
    Φ executeVal ⊢ forRangePostcondition P Φ breakVal := by
  iintro H
  unfold forRangePostcondition
  iright; iright; ileft
  iframe H
  ipureintro; rfl

theorem forRangePostcondition_return (P : IProp GF) (Φ : val → IProp GF) (v : val) :
    Φ (returnVal v) ⊢ forRangePostcondition P Φ (returnVal v) := by
  iintro H
  unfold forRangePostcondition
  iright; iright; iright; ileft
  iexists v
  iframe H
  ipureintro; rfl

theorem forRangePostcondition_labeled (P : IProp GF) (Φ : val → IProp GF) (bv : val)
    (h : isLabeledOutcome bv) :
    Φ bv ⊢ forRangePostcondition P Φ bv := by
  iintro H
  unfold forRangePostcondition
  iright; iright; iright; iright; iright
  iframe H
  ipureintro; exact h

set_option maxRecDepth 20000 in
open github_com.mit_pdos.perennial.goose.model.strings in
/-- A range loop over the string `str`: `P i` is the invariant before the `i`-th
iteration, which runs the body with the rune at byte index `k` and its value `r`,
`(go.runes str)[i] = (k, r)`. -/
theorem wp_string_for_range (str : GoString) (body : GoFunc) (P : Nat → IProp GF)
    (Φ : val → IProp GF) :
    P 0 -∗
    □ (∀ (i k : Nat) (r : w32), ⌜(go.runes str)[i]? = some (k, r)⌝ -∗ P i -∗
        WP (App (App (Val #body) (Val #(W64 k))) (Val #r)) @ s; E
          {{ forRangePostcondition (P (i + 1)) Φ }}) -∗
    (P (go.runes str).length -∗ Φ executeVal) -∗
    WP (App (App (Val string.forRange) (Val #str)) (Val #body)) @ s; E {{ Φ }} := by
  iintro HP #Hiter HΦ
  unfold string.forRange
  wp_call
  wp_auto
  ihave Hinv : (∃ (j n : Nat),
      "i" ∷ i_ptr ↦ W64 n ∗
      "HP" ∷ P j ∗
      "HΦ" ∷ (P (go.runes str).length -∗ Φ executeVal) ∗
      "%Hn" ∷ ⌜(go.runes str).drop j = go.runesFrom str (str.length - n) n ∧ n ≤ str.length ∧
        j ≤ (go.runes str).length⌝ :
      IProp GF) $$ [i HP HΦ]
  · iexists 0, 0
    iframe
    ipureintro
    exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  wp_for Hinv
  wp_apply wp_string_len with %Hlen
  by_cases hn : n < str.length
  · have hc : sint.Z (W64 (n : Int)) < sint.Z (W64 (str.length : Int)) := by word
    simp only [decide_eq_true hc, decide_true, ↓reduceIte]
    wp_call
    wp_auto
    have hsn : sint.nat (W64 (n : Int)) = n := by word
    have h0 : 0 ≤ sint.Z (W64 (n : Int)) := by word
    have h1 : sint.nat (W64 (n : Int)) < str.length := by rw [hsn]; exact hn
    wp_apply wp_DecodeRune str (W64 n) h0 h1
    rw [hsn]
    have hcons := go.runesFrom_cons str n hn
    have hj : (go.runes str)[j]? = some (n, (go.decodeRune str n).1) := by
      have h := congrArg (·[0]?) Hn.1
      simp only [hcons, List.getElem?_drop] at h
      simpa using h
    iapply wp_wand $$ (Hiter $$ %j %n %_ %hj HP)
    iintro %bv Hpost
    have hnext := go.decodeRune_snd str n hn
    have hlt : j < (go.runes str).length := (List.getElem?_eq_some_iff.1 hj).1
    have hdrop : (go.runes str).drop (j + 1) =
        go.runesFrom str (str.length - (go.decodeRune str n).2) (go.decodeRune str n).2 := by
      have h := congrArg List.tail Hn.1
      simpa [hcons, List.tail_drop] using h
    unfold forRangePostcondition
    icases Hpost with (⟨%hbv, HP⟩ | ⟨%hbv, HP⟩ | ⟨%hbv, HΦ'⟩ | ⟨%v, %hbv, HΦ'⟩ | ⟨%p, %hbv, HΦ'⟩ |
      ⟨%hbv, HΦ'⟩)
    · subst hbv
      iapply wp_for_post_continue
      wp_call
      iexists (j + 1), (go.decodeRune str n).2
      iframe
      ipureintro
      exact ⟨hdrop, hnext.2, by omega⟩
    · subst hbv
      iapply wp_for_post_do
      wp_call
      iexists (j + 1), (go.decodeRune str n).2
      iframe
      ipureintro
      exact ⟨hdrop, hnext.2, by omega⟩
    · subst hbv
      iapply wp_for_post_break
      iexact HΦ'
    · subst hbv
      iapply wp_for_post_return
      iexact HΦ'
    · subst hbv
      iapply wp_for_post_panic
      iexact HΦ'
    · iapply wp_for_post_labeled _ _ _ _ _ _ hbv
      iexact HΦ'
  · have hc : ¬ sint.Z (W64 (n : Int)) < sint.Z (W64 (str.length : Int)) := by word
    simp only [decide_eq_false hc, decide_eq_false false_neq_true, Bool.false_eq_true,
      ↓reduceIte, _root_.decide_true]
    have hend : (go.runes str).drop j = [] := by
      rw [Hn.1]; exact go.runesFrom_end str n (by omega)
    have hjl : j = (go.runes str).length := by
      have := List.drop_eq_nil_iff.1 hend; omega
    subst hjl
    iapply HΦ $$ HP

theorem bytesPointsto_bounds (l : Loc) (dq : DFrac) (bs : List w8) (hne : bs ≠ []) :
    bytesPointsto (GF := GF) l dq bs ⊢ ⌜0 < l.addr ∧ l.addr + bs.length ≤ maxAddr⌝ := by
  induction bs generalizing l with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    unfold bytesPointsto
    iintro ⟨Hb, Hbs⟩
    icases heapPointsto_pos l dq _ $$ Hb with %Hpos
    icases heapPointsto_lt_maxAddr l dq _ $$ Hb with %Hlt
    cases bs with
    | nil => ipureintro; simp; omega
    | cons b' bs' =>
      icases ih (l +ₗ 1) (by simp) $$ Hbs with %Hrest
      ipureintro
      simp only [Loc.add, List.length_cons] at Hrest ⊢
      omega

theorem wp_unsafe_string_read (l : Loc) (bs : List w8) (dq : DFrac)
    (hbnd : bs ≠ [] → 0 < l.addr ∧ l.addr + bs.length ≤ maxAddr)
    (hlen : (bs.length : Int) < 2 ^ 63) :
    {{ ▷ bytesPointsto (GF := GF) l dq bs }}
      (App (Val string.unsafeRead) (Val (PairV #l #(W64 bs.length)))) @ s; E
    {{ RET #(bs : GoString); bytesPointsto l .discard bs }} := by
  induction bs generalizing l with
  | nil =>
    unfold string.unsafeRead bytesPointsto
    iintro %Φ >_ HΦ
    wp_call
    wp_pures
    iapply HΦ
    itrivial
  | cons b bs ih =>
    have ⟨hpos, hmax⟩ := hbnd (by simp)
    have hgt0 : ¬ sint.Z (W64 (b :: bs).length) ≤ sint.Z (W64 0) := by
      simp only [List.length_cons] at hlen ⊢
      word
    unfold bytesPointsto
    iintro %Φ >Hbs HΦ
    icases Hbs with ⟨Hb, Hbs⟩
    imod heapPointsto_persist l dq (LitV (LitByte b)) $$ Hb with #Hdisc
    unfold string.unsafeRead
    wp_call
    wp_pures
    rw [decide_eq_false hgt0]
    wp_pures
    wp_apply (wp_start_read l .discard (LitV (LitByte b))) $$ Hdisc with _
    have hb : LitV (LitByte b) = #b := (congrFun (go.intoVal_unfold w8) b).symm
    rw [hb]
    wp_pures
    have hrec : (glv(rec: "go" "arg" :=
        let: ("p", "rem") := "arg" in
        if: "rem" ≤⟨go.int64⟩ #(W64 0) then #([] : GoString)
        else
          let: "b" := StartRead "p" in
          let: "s" := InternalByteToString "b" in
          "s" +⟨go.string⟩ ("go" ("p" +⟨go.PointerType go.uint8⟩ #(W64 1), "rem" -⟨go.int64⟩ #(W64 1))))) =
        string.unsafeRead := by
      unfold string.unsafeRead; rfl
    rw [hrec]
    wp_bind
    wp_pures
    haveI := go.tagged_steps _ _ _ _
      (go.is_go_op_pointer_plus go.uint8 l (W64 1)
        (by simp only [Loc.add, show sint.Z (W64 1) = 1 from rfl, List.length_cons] at hmax ⊢; omega))
    iapply wp_go_step_receipt' _ _ _ _ rfl
    inext; iintro - -
    iapply wp_value'
    wp_bind
    haveI := go.tagged_steps _ _ _ _ (go.sub_int64 (W64 (b :: bs).length) (W64 1))
    wp_pures
    have hsub : W64 (b :: bs).length - W64 1 = W64 bs.length := by
      simp only [List.length_cons] at hlen ⊢; word
    rw [hsub]
    wp_pures
    have hbnd' : bs ≠ [] → 0 < (l +ₗ 1).addr ∧ (l +ₗ 1).addr + bs.length ≤ maxAddr := by
      intro _; simp only [Loc.add, List.length_cons] at hmax ⊢; omega
    rw [show sint.Z (W64 1) = 1 from rfl]
    wp_apply (ih (l +ₗ 1) hbnd' (by simp at hlen; omega)) $$ Hbs with Hbs
    haveI := go.tagged_steps _ _ _ _ (go.plus_string [b] bs)
    wp_pures
    simp only [List.singleton_append]
    iapply HΦ
    iframe Hdisc Hbs

private theorem wp_unsafe_string_if (l : Loc) (bs : List w8) (dq : DFrac) :
    ⊢ ∀ Φ, bytesPointsto (GF := GF) l dq bs -∗
      (bytesPointsto l .discard bs -∗ Φ #(bs : GoString)) -∗
      WP (if sint.Z (W64 bs.length) < 0 then Panic "unsafe.String: len out of range"
          else if sint.Z (W64 bs.length) = 0 then #([] : GoString)
          else if l = null then Panic "unsafe.String: ptr is nil and len is not zero"
          else if 2 ^ 64 < l.addr + sint.Z (W64 bs.length) then Panic "unsafe.String: len out of range"
          else string.unsafeRead (Val (PairV #l #(W64 bs.length)))) @ s; E {{ Φ }} := by
  cases bs with
  | nil =>
    unfold bytesPointsto
    iintro %Φ _ HΦ
    rw [show W64 (↑([] : List w8).length) = W64 0 from rfl]
    simp only [show sint.Z (W64 0) = 0 from rfl]
    wp_pures
    iapply HΦ
    itrivial
  | cons b bs =>
    iintro %Φ Hbs HΦ
    icases bytesPointsto_bounds l dq (b :: bs) (by simp) $$ Hbs with %Hbnd
    have hmax : (b :: bs).length ≤ maxAddr := by omega
    have hlen : ((b :: bs).length : Int) < 2 ^ 63 := by
      simp only [maxAddr] at hmax; omega
    have hneg : ¬ sint.Z (W64 (b :: bs).length) < 0 := by word
    have hzero : ¬ sint.Z (W64 (b :: bs).length) = 0 := by
      simp only [List.length_cons] at hlen ⊢; word
    have hnn : l ≠ null := by
      intro h; rw [h] at Hbnd; simp [null] at Hbnd
    have hof : ¬ 2 ^ 64 < l.addr + sint.Z (W64 (b :: bs).length) := by
      simp only [maxAddr] at Hbnd
      have hs : sint.Z (W64 (b :: bs).length) = (b :: bs).length := by word
      omega
    simp only [hneg, hzero, hnn, hof, ↓reduceIte]
    wp_apply (wp_unsafe_string_read l (b :: bs) dq (fun _ => Hbnd) hlen) $$ Hbs with Hbs
    iapply HΦ $$ Hbs

theorem wp_internal_unsafe_string (l : Loc) (bs : List w8) (dq : DFrac) :
    {{ ▷ bytesPointsto (GF := GF) l dq bs }}
      (App (Val (GoInstruction InternalUnsafeString)) (Val (PairV #l #(W64 bs.length)))) @ s; E
    {{ RET #(bs : GoString); bytesPointsto l .discard bs }} := by
  iintro %Φ >Hbs HΦ
  wp_pures
  iapply (wp_unsafe_string_if l bs dq) $$ Hbs
  iexact HΦ

theorem wp_unsafe_string {it : go.GoType} [go.IsInteger it]
    (l : Loc) (n : val) (bs : List w8) (dq : DFrac)
    (hn : n.isPanic = false)
    (hconv : ⟦Convert it go.int64, n⟧ ⤳[under] #(W64 bs.length)) :
    {{ ▷ bytesPointsto (GF := GF) l dq bs }}
      (App (App (Val #(functions «unsafe».String [it])) (Val #l)) (Val n)) @ s; E
    {{ RET #(bs : GoString); bytesPointsto l .discard bs }} := by
  haveI := go.tagged_steps _ _ _ _ hconv
  wp_start as >Hbs
  wp_pures
  iapply (wp_unsafe_string_if l bs dq) $$ Hbs
  iexact HΦ

end proof

end Perennial
