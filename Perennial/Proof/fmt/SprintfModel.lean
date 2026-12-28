/-
Specs of the helpers of the model printer of `fmt` (`goose/model/overlay/fmt`): `chooseString`,
the calls of the primitive `underlyingAs[T]`, and `formatInt`, `formatHex`, `intVerb`, `intArg`,
`namedIntArg`, `anyIntArg`, `strArg` and `formatArg`.
-/
module

public import Perennial.Proof.fmt.Directives
public import Perennial.Spec.internal.gomodel.ChooseUint64
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace fmt

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

theorem State_ty_eq : State.ty = go.GoType.Named go!"fmt.State" [] := by
  unfold State.ty; rfl

/-- A call of the primitive `underlyingAs[T]` is the instruction `TypeAssertUnderlying2 T`. -/
theorem underlyingAs_call (T : go.GoType) :
    #(functions underlyingAs [T]) =
      (LamV "x" (App (Val (GoInstruction (TypeAssertUnderlying2 T))) (Var "x"))) :=
  func_unfold

/-- A call of `kindIs[T]` is its body. -/
theorem kindIs_call (T : go.GoType) : #(functions kindIs [T]) = kindIs.impl T :=
  func_unfold

/-- `wp_auto`, also stepping into the calls of `underlyingAs[T]` and `kindIs[T]`, whose results
are those of the instruction `TypeAssertUnderlying2 T`; fails if it makes no progress. -/
macro "wp_auto_kind" : tactic =>
  `(tactic| (first | wp_auto | (rw [underlyingAs_call]; try wp_auto) | (rw [kindIs_call]; unfold kindIs.impl; try wp_auto)) <;> repeat (first | (rw [underlyingAs_call]; try wp_auto) | (rw [kindIs_call]; unfold kindIs.impl; try wp_auto)))

/-- `fmt.chooseString` (the model printer's arbitrary string) returns some string. -/
theorem wp_chooseString
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG)) :
    {{ (True : IProp GF) }}
      (App (Val (@! chooseString)) (Val #()))
    {{ (s : GoString), RET #s; True }} := by
  wp_start
  wp_auto
  ihave IH : iprop(∃ str : GoString, "s" ∷ s_ptr ↦ str) $$ [s]
  · iexists _; iframe
  wp_for IH
  wp_apply wp_ChooseUint64 as %c -
  wp_if_destruct
  · wp_apply wp_ChooseUint64 as %b -
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := w8) (t := go.byte) [W8 (uint.Z b)]
    wp_auto
    rw [show go.arrayLiteralSize
      [KeyedElement none (ElementExpression go.byte #(W8 (uint.Z b)))] = 1 from rfl]
    isplitl []
    · ipureintro; rfl
    iintro %sl_ptr ⟨Hsl, -⟩
    wp_apply wp_bytes_to_string $$ Hsl as -
    wp_for_post
    iframe
    iexists _
    iframe
  · have Hf : (!decide (c = W64 0)) = false := by
      revert Hif; cases (!decide (c = W64 0)) <;> simp
    rw [Hf]
    simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    iapply HΦ; itrivial

/-- The integer of sign `neg` and magnitude `mag`. -/
def signedValue (neg : Bool) (mag : w64) : Int := if neg then -uint.Z mag else uint.Z mag

theorem decimalPad_signedValue_false (w : Nat) (mag : w64) :
    decimalPad w (signedValue false mag) = padZeros w (decimalNat (uint.nat mag)) := by
  have h : (uint.Z mag).natAbs = uint.nat mag := by word
  simp only [decimalPad, signedValue, Bool.false_eq_true, ↓reduceIte, h]
  rw [ite_eq_right (by word)]

theorem decimalPad_signedValue_true (w : Nat) (mag : w64) (hmag : uint.Z mag ≠ 0) :
    decimalPad w (signedValue true mag) = W8 45 :: padZeros (w - 1) (decimalNat (uint.nat mag)) := by
  have h : (-uint.Z mag).natAbs = uint.nat mag := by word
  simp only [decimalPad, signedValue, ↓reduceIte, h]
  rw [ite_eq_left (by word)]

/-- The helper `fmt.formatInt` of the model of `Sprintf`: the decimal of the integer of sign `neg`
and magnitude `mag` (non-zero if `neg`), zero-padded to `width`. -/
theorem wp_formatInt (neg : Bool) (mag width : w64) (hneg : neg = true → uint.Z mag ≠ 0)
    (hw : 0 ≤ sint.Z width ∧ sint.Z width ≤ 1000000) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! formatInt)) (Val #neg)) (Val #mag)) (Val #width))
    {{ RET #(decimalPad (sint.nat width) (signedValue neg mag)); True }} := by
  wp_start
  wp_auto
  ihave IH : iprop(∃ (m : w64) (ds : GoString),
      "mag" ∷ mag_ptr ↦ m ∗
      "digits" ∷ digits_ptr ↦ ds ∗
      "%Hds" ∷ ⌜decimalNat (uint.nat mag) = decimalNat (uint.nat m) ++ ds⌝) $$ [mag digits]
  · iexists _, _
    iframe
    ipureintro
    simp [show zero_val GoString = [] from rfl]
  wp_for IH
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w8) (t := go.byte) [W8 (uint.Z (m % W64 10)) + W8 48]
  wp_auto
  rw [show go.arrayLiteralSize
    [KeyedElement none (ElementExpression go.byte #(W8 (uint.Z (m % W64 10)) + W8 48))] = 1 from rfl]
  isplitl []
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, -⟩
  wp_apply wp_bytes_to_string $$ Hsl as -
  have Hdig : W8 (uint.Z (m % W64 10)) + W8 48 = digitByte (uint.nat m % 10) := by
    unfold digitByte; word
  rw [Hdig]
  wp_if_destruct
  · -- the last digit
    wp_for_post
    have Hm : uint.nat m < 10 := by
      have := congrArg uint.Z Hif; word
    have HD : decimalNat (uint.nat mag) = [digitByte (uint.nat m % 10)] ++ ds := by
      rw [Hds, decimalNat_of_lt Hm, Nat.mod_eq_of_lt Hm]
    rw [← HD]
    generalize HDdef : decimalNat (uint.nat mag) = D
    have HDlen : D.length ≤ 20 := by
      rw [← HDdef]
      exact length_decimalNat_le _ 20 (by omega) (by word)
    -- the width without the sign
    obtain ⟨w1, W, Hw1, HW, Hwc⟩ : ∃ (w1 : w64) (W : Nat),
        (if neg then width - W64 1 else width) = w1 ∧
        W = (if neg then sint.nat width - 1 else sint.nat width) ∧
        ∀ n : Nat, n < 2 ^ 63 → (sint.Z (W64 n) < sint.Z w1 ↔ n < W) := by
      refine ⟨_, _, rfl, rfl, ?_⟩
      intro n hn
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (try word)
    cases neg
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at Hw1 HW
      subst Hw1
      wp_auto
      ihave IH2 : iprop(∃ (k : Nat),
          "digits" ∷ digits_ptr ↦ (List.replicate k (W8 48) ++ D) ∗
          "%Hk" ∷ ⌜k ≤ W - D.length⌝) $$ [digits]
      · iexists 0; iframe; ipureintro; simp
      wp_for IH2
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
      wp_if_destruct
      · -- one more `0`
        have Hlt := (Hwc _ Hlen).1 (of_decide_eq_true (go.intoVal_inj Hif))
        wp_for_post
        iframe
        iexists k + 1
        have h48 : (48#8 : w8) = W8 48 := by decide
        rw [h48, List.singleton_append,
          show W8 48 :: (List.replicate k (W8 48) ++ D) = List.replicate (k + 1) (W8 48) ++ D from rfl]
        iframe
        ipureintro
        simp only [List.length_append, List.length_replicate] at Hlt
        omega
      · have Hge : ¬ (List.replicate k (W8 48) ++ D).length < W := fun h =>
          Hif (by rw [decide_eq_true ((Hwc _ Hlen).2 h)])
        simp only [decide_eq_false (fun h => Hge ((Hwc _ Hlen).1 h)),
          Bool.false_eq_true, ↓reduceIte]
        have Hpad : List.replicate k (W8 48) ++ D = padZeros W D := by
          unfold padZeros
          simp only [List.length_append, List.length_replicate] at Hge
          congr 2
          omega
        rw [Hpad]
        wp_auto
        rw [← HDdef]
        first
        | rw [decimalPad_signedValue_false, ← HW]
        | rw [decimalPad_signedValue_true _ _ (hneg rfl), ← HW,
            show ([45#8] ++ padZeros W (decimalNat (uint.nat mag))) =
              W8 45 :: padZeros W (decimalNat (uint.nat mag)) from by
                rw [show (45#8 : w8) = W8 45 by decide]; rfl]
        iapply HΦ
        itrivial
    done
  · wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro
    have Hm : 10 ≤ uint.nat m := by
      have : m / W64 10 ≠ W64 0 := fun h => Hif (by rw [h])
      word
    rw [Hds, decimalNat_of_ge Hm, show uint.nat (m / W64 10) = uint.nat m / 10 by word]
    simp

theorem widthPad_signedValue_false (upper : Bool) (w : Nat) (mag : w64) :
    widthPad 16 upper w (signedValue false mag) = padZeros w (hexNatB upper (uint.nat mag)) := by
  have h : (uint.Z mag).natAbs = uint.nat mag := by word
  simp only [widthPad, signedValue, Bool.false_eq_true, ↓reduceIte, h, digitsIn_16]
  rw [ite_eq_right (by word)]

theorem widthPad_signedValue_true (upper : Bool) (w : Nat) (mag : w64) (hmag : uint.Z mag ≠ 0) :
    widthPad 16 upper w (signedValue true mag) =
      W8 45 :: padZeros (w - 1) (hexNatB upper (uint.nat mag)) := by
  have h : (-uint.Z mag).natAbs = uint.nat mag := by word
  simp only [widthPad, signedValue, ↓reduceIte, h, digitsIn_16]
  rw [ite_eq_left (by word)]

/-- The helper `fmt.hexNibble`: the hexadecimal digit of `d` (below 16). -/
theorem wp_hexNibble (d : w8) (upper : Bool) (hd : uint.nat d < 16) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! hexNibble)) (Val #d)) (Val #upper))
    {{ (r : w8), RET #r; ⌜r = hexNibbleByte upper (uint.nat d)⌝ }} := by
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ; ipureintro
    unfold hexNibbleByte
    rw [ite_eq_left (by word)]
    word
  wp_if_destruct
  · iapply HΦ; ipureintro
    unfold hexNibbleByte
    rw [ite_eq_right (by word)]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    word
  · iapply HΦ; ipureintro
    unfold hexNibbleByte
    rw [ite_eq_right (by word)]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    word

/-- The helper `fmt.formatHex` of the model of `Sprintf`: the hexadecimal of the integer of sign
`neg` and magnitude `mag` (non-zero if `neg`), upper-case if `upper`, zero-padded to `width`. -/
theorem wp_formatHex (neg : Bool) (mag width : w64) (upper : Bool)
    (hneg : neg = true → uint.Z mag ≠ 0) (hw : 0 ≤ sint.Z width ∧ sint.Z width ≤ 1000000) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! formatHex)) (Val #neg)) (Val #mag)) (Val #width)) (Val #upper))
    {{ RET #(widthPad 16 upper (sint.nat width) (signedValue neg mag)); True }} := by
  wp_start
  wp_auto
  ihave IH : iprop(∃ (m : w64) (ds : GoString),
      "mag" ∷ mag_ptr ↦ m ∗
      "digits" ∷ digits_ptr ↦ ds ∗
      "%Hds" ∷ ⌜hexNatB upper (uint.nat mag) = hexNatB upper (uint.nat m) ++ ds⌝) $$ [mag digits]
  · iexists _, _
    iframe
    ipureintro
    simp [show zero_val GoString = [] from rfl]
  wp_for IH
  wp_apply (wp_hexNibble (W8 (uint.Z (m % W64 16))) upper (by word)) as %d %Hd
  have Hdig : d = hexDigitByteB upper (uint.nat m % 16) := by
    rw [Hd, hexNibbleByte_eq, show uint.nat (W8 (uint.Z (m % W64 16))) = uint.nat m % 16 by word]
  subst Hdig
  try wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w8) (t := go.byte) [hexDigitByteB upper (uint.nat m % 16)]
  wp_auto
  rw [show go.arrayLiteralSize
    [KeyedElement none (ElementExpression go.byte #(hexDigitByteB upper (uint.nat m % 16)))] = 1
      from rfl]
  isplitl []
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, -⟩
  wp_apply wp_bytes_to_string $$ Hsl as -
  wp_if_destruct
  · -- the last digit
    wp_for_post
    have Hm : uint.nat m < 16 := by
      have := congrArg uint.Z Hif; word
    have HD : hexNatB upper (uint.nat mag) = [hexDigitByteB upper (uint.nat m % 16)] ++ ds := by
      rw [Hds, hexNatB_of_lt upper Hm, Nat.mod_eq_of_lt Hm]
    rw [← HD]
    generalize HDdef : hexNatB upper (uint.nat mag) = D
    have HDlen : D.length ≤ 20 := by
      rw [← HDdef]
      have hmag : uint.nat mag < 16 ^ 16 := by word
      cases upper
      · exact Nat.le_trans (length_hexNat_le _ 16 (by omega) hmag) (by omega)
      · exact Nat.le_trans (length_hexNatU_le _ 16 (by omega) hmag) (by omega)
    -- the width without the sign
    obtain ⟨w1, W, Hw1, HW, Hwc⟩ : ∃ (w1 : w64) (W : Nat),
        (if neg then width - W64 1 else width) = w1 ∧
        W = (if neg then sint.nat width - 1 else sint.nat width) ∧
        ∀ n : Nat, n < 2 ^ 63 → (sint.Z (W64 n) < sint.Z w1 ↔ n < W) := by
      refine ⟨_, _, rfl, rfl, ?_⟩
      intro n hn
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (try word)
    cases neg
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at Hw1 HW
      subst Hw1
      wp_auto
      ihave IH2 : iprop(∃ (k : Nat),
          "digits" ∷ digits_ptr ↦ (List.replicate k (W8 48) ++ D) ∗
          "%Hk" ∷ ⌜k ≤ W - D.length⌝) $$ [digits]
      · iexists 0; iframe; ipureintro; simp
      wp_for IH2
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
      wp_if_destruct
      · -- one more `0`
        have Hlt := (Hwc _ Hlen).1 (of_decide_eq_true (go.intoVal_inj Hif))
        wp_for_post
        iframe
        iexists k + 1
        have h48 : (48#8 : w8) = W8 48 := by decide
        rw [h48, List.singleton_append,
          show W8 48 :: (List.replicate k (W8 48) ++ D) = List.replicate (k + 1) (W8 48) ++ D from rfl]
        iframe
        ipureintro
        simp only [List.length_append, List.length_replicate] at Hlt
        omega
      · have Hge : ¬ (List.replicate k (W8 48) ++ D).length < W := fun h =>
          Hif (by rw [decide_eq_true ((Hwc _ Hlen).2 h)])
        simp only [decide_eq_false (fun h => Hge ((Hwc _ Hlen).1 h)),
          Bool.false_eq_true, ↓reduceIte]
        have Hpad : List.replicate k (W8 48) ++ D = padZeros W D := by
          unfold padZeros
          simp only [List.length_append, List.length_replicate] at Hge
          congr 2
          omega
        rw [Hpad]
        wp_auto
        rw [← HDdef]
        first
        | rw [widthPad_signedValue_false, ← HW]
        | rw [widthPad_signedValue_true _ _ _ (hneg rfl), ← HW,
            show ([45#8] ++ padZeros W (hexNatB upper (uint.nat mag))) =
              W8 45 :: padZeros W (hexNatB upper (uint.nat mag)) from by
                rw [show (45#8 : w8) = W8 45 by decide]; rfl]
        iapply HΦ
        itrivial
    done
  · wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro
    have Hm : 16 ≤ uint.nat m := by
      have : m / W64 16 ≠ W64 0 := fun h => Hif (by rw [h])
      word
    rw [Hds, hexNatB_of_ge upper Hm, show uint.nat (m / W64 16) = uint.nat m / 16 by word]
    simp

/-- The helper `fmt.intVerb` of the model of `Sprintf`: at the `%` at index `i` of `format`, the
integer directive that follows, `parseIntVerb` of the format after the `%`, with the index after
it. -/
theorem wp_intVerb (format : GoString) (i : w64)
    (Hi : 0 ≤ sint.Z i ∧ sint.Z i < (format.length : Int)) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! intVerb)) (Val #format)) (Val #i))
    {{ (w next : w64) (ok : Bool), RET (PairV (PairV #w #next) #ok);
        ⌜ok = true → parseIntVerb (format.drop (sint.nat i + 1)) =
            some (sint.nat w, format.drop (sint.nat next)) ∧
          0 ≤ sint.Z w ∧ sint.Z w ≤ 1000000 ∧ sint.Z i + 1 < sint.Z next ∧
          sint.Z next ≤ (format.length : Int)⌝ ∗
        ⌜ok = false → parseIntVerb (format.drop (sint.nat i + 1)) = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hflen
  wp_if_destruct
  · -- a byte `c` after the `%`
    have Hlt : sint.nat i + 1 < format.length := by word
    obtain ⟨c, Hc, Hdrop⟩ : ∃ c, format[sint.nat i + 1]? = some c ∧
        format.drop (sint.nat i + 1) = c :: format.drop (sint.nat i + 2) :=
      ⟨_, List.getElem?_eq_getElem Hlt, List.drop_eq_getElem_cons Hlt⟩
    have Hidx : format[sint.nat (i + W64 1)]? = some c := by
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]; exact Hc
    rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
    wp_auto
    have Hdrop2 : sint.nat (i + W64 2) = sint.nat i + 2 := by word
    by_cases hd : c = W8 100 ∨ c = W8 118
    · -- `%d` or `%v`
      rcases hd with h | h
      · subst h
        simp only [_root_.decide_true]
        wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro _
          rw [Hdrop, Hdrop2]
          refine ⟨by simp [parseIntVerb] <;> rfl, by word, by word, by word, by word⟩
        · ipureintro; intro h; cases h
      · subst h
        rw [decide_eq_false (by decide)]
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
        wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro _
          rw [Hdrop, Hdrop2]
          refine ⟨by simp [parseIntVerb] <;> rfl, by word, by word, by word, by word⟩
        · ipureintro; intro h; cases h
    · rw [not_or] at hd
      rw [decide_eq_false hd.1]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
      wp_auto
      rw [decide_eq_false hd.2]
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
      rw [decide_eq_true Hif]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
      wp_auto
      by_cases h0 : c = W8 48
      · subst h0
        simp only [_root_.decide_true]
        wp_auto
        ihave IH : iprop(∃ (jv wv : w64) (Wn : Nat),
            "j" ∷ j_ptr ↦ jv ∗
            "width" ∷ width_ptr ↦ wv ∗
            "%Hinv" ∷ ⌜sint.Z wv = Wn ∧ Wn ≤ 10000009 ∧ sint.Z i + 2 ≤ sint.Z jv ∧
              sint.Z jv ≤ format.length ∧
              scanWidth 0 (format.drop (sint.nat i + 2)) =
                scanWidth Wn (format.drop (sint.nat jv))⌝) $$ [j width]
        · iexists _, _, 0
          iframe
          ipureintro
          refine ⟨rfl, by omega, by word, by word, by rw [Hdrop2]⟩
        wp_for IH
        obtain ⟨HWn, HWb, Hj1, Hj2, Hscan⟩ := Hinv
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
        wp_if_destruct
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [List.drop_eq_nil_of_le (by word)]; rfl
        rotate_right
        have Hjlt : sint.nat jv < format.length := by word
        obtain ⟨cj, Hcj, Hdropj⟩ : ∃ cj, format[sint.nat jv]? = some cj ∧
            format.drop (sint.nat jv) = cj :: format.drop (sint.nat jv + 1) :=
          ⟨_, List.getElem?_eq_getElem Hjlt, List.drop_eq_getElem_cons Hjlt⟩
        rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hcj]
        wp_auto
        wp_if_destruct
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [Hdropj, scanWidth, ite_eq_right (by rintro ⟨h1, -, -⟩; apply Hif; word)]
        rotate_right
        rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hcj]
        wp_auto
        wp_if_destruct
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [Hdropj, scanWidth, ite_eq_right (by rintro ⟨-, h2, -⟩; apply Hif; word)]
        rotate_right
        by_cases Hwle : sint.Z wv ≤ sint.Z (W64 1000000)
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [Hdropj, scanWidth, ite_eq_right (by rintro ⟨-, -, h3⟩; apply Hwle; word)]
        simp only [decide_eq_false Hwle, Bool.false_eq_true, ↓reduceIte]
        rotate_right
        simp only [decide_eq_true Hwle, ↓reduceIte]
        -- a digit: the loop goes on
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hcj]
        wp_auto
        wp_for_post
        iframe
        iexists _, _, Wn * 10 + (uint.nat cj - 48)
        iframe
        ipureintro
        refine ⟨by word, by word, by word, by word, ?_⟩
        rw [Hscan, Hdropj, scanWidth, ite_eq_left ⟨by word, by word, by word⟩,
          show sint.nat (jv + W64 1) = sint.nat jv + 1 by word]
        -- the end of the width: the four ways out of the loop
        all_goals
          have Hsc : scanWidth 0 (format.drop (sint.nat i + 2)) =
              (Wn, format.drop (sint.nat jv)) := Hscan.trans Hexit
          have Hparse : parseIntVerb (format.drop (sint.nat i + 1)) =
              (match format.drop (sint.nat jv) with
                | d :: rest =>
                  if (d :: rest).length < (format.drop (sint.nat i + 2)).length ∧ d = W8 100 ∧
                    Wn ≤ 1000000 then some (Wn, rest) else none
                | [] => none) := by
            rw [Hdrop, parseIntVerb, ite_eq_right (by rintro (h | h) <;> simp_all),
              ite_eq_left rfl, Hsc]
            generalize format.drop (sint.nat jv) = l
            cases l <;> rfl
          clear Hexit Hscan Hsc
          (try wp_auto)
          wp_if_destruct
          · -- a digit was read
            wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
            wp_if_destruct
            · have Hk : sint.nat jv < format.length := by word
              obtain ⟨ck, Hck, Hdropk⟩ : ∃ ck, format[sint.nat jv]? = some ck ∧
                  format.drop (sint.nat jv) = ck :: format.drop (sint.nat jv + 1) :=
                ⟨_, List.getElem?_eq_getElem Hk, List.drop_eq_getElem_cons Hk⟩
              rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hck]
              wp_auto
              by_cases hck : ck = W8 100
              · subst hck
                simp only [_root_.decide_true]
                wp_auto
                by_cases Hwle' : sint.Z wv ≤ sint.Z (W64 1000000)
                · simp only [decide_eq_true Hwle']
                  wp_auto
                  iapply HΦ
                  isplitl []
                  · ipureintro; intro _
                    refine ⟨?_, by word, by word, by word, by word⟩
                    rw [Hparse, Hdropk]
                    dsimp only
                    rw [ite_eq_left ⟨by simp; word, rfl, by word⟩,
                      show sint.nat (jv + W64 1) = sint.nat jv + 1 by word,
                      show sint.nat wv = Wn by word]
                  · ipureintro; intro h; cases h
                · simp only [decide_eq_false Hwle']
                  wp_auto
                  iapply HΦ
                  isplitl []
                  · ipureintro; intro h; cases h
                  · ipureintro; intro _
                    rw [Hparse, Hdropk]
                    dsimp only
                    rw [ite_eq_right (by rintro ⟨-, -, h⟩; apply Hwle'; word)]
              · rw [decide_eq_false hck]
                wp_auto
                iapply HΦ
                isplitl []
                · ipureintro; intro h; cases h
                · ipureintro; intro _
                  rw [Hparse, Hdropk]
                  dsimp only
                  rw [ite_eq_right (by rintro ⟨-, h, -⟩; exact hck h)]
            · iapply HΦ
              isplitl []
              · ipureintro; intro h; cases h
              · ipureintro; intro _
                rw [Hparse, List.drop_eq_nil_of_le (by word)]
          · -- no digit
            iapply HΦ
            isplitl []
            · ipureintro; intro h; cases h
            · ipureintro; intro _
              rw [Hparse, show sint.nat jv = sint.nat i + 2 by word]
              split
              · rw [ite_eq_right (by rintro ⟨h, -, -⟩; simp_all)]
              · rfl
      · rw [decide_eq_false h0]
        wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro h; cases h
        · ipureintro; intro _
          rw [Hdrop]
          simp only [parseIntVerb, hd.1, hd.2, h0, _root_.or_self, ↓reduceIte]
  · -- a trailing `%`
    have Hnil : format.drop (sint.nat i + 1) = [] := List.drop_eq_nil_of_le (by word)
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
    wp_if_destruct
    · exfalso; word
    · iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _; rw [Hnil]; rfl

/-- The helper `fmt.hexVerb` of the model of `Sprintf`: at the `%` at index `i` of `format`, the
hexadecimal directive that follows, `parseHexVerb` of the format after the `%`, with the index after
it. -/
theorem wp_hexVerb (format : GoString) (i : w64)
    (Hi : 0 ≤ sint.Z i ∧ sint.Z i < (format.length : Int)) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! hexVerb)) (Val #format)) (Val #i))
    {{ (w : w64) (upper : Bool) (next : w64) (ok : Bool),
        RET (PairV (PairV (PairV #w #upper) #next) #ok);
        ⌜ok = true → parseHexVerb (format.drop (sint.nat i + 1)) =
            some (upper, sint.nat w, format.drop (sint.nat next)) ∧
          0 ≤ sint.Z w ∧ sint.Z w ≤ 1000000 ∧ sint.Z i + 1 < sint.Z next ∧
          sint.Z next ≤ (format.length : Int)⌝ ∗
        ⌜ok = false → parseHexVerb (format.drop (sint.nat i + 1)) = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hflen
  wp_if_destruct
  · -- a byte `c` after the `%`
    have Hlt : sint.nat i + 1 < format.length := by word
    obtain ⟨c, Hc, Hdrop⟩ : ∃ c, format[sint.nat i + 1]? = some c ∧
        format.drop (sint.nat i + 1) = c :: format.drop (sint.nat i + 2) :=
      ⟨_, List.getElem?_eq_getElem Hlt, List.drop_eq_getElem_cons Hlt⟩
    have Hidx : format[sint.nat (i + W64 1)]? = some c := by
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]; exact Hc
    rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
    wp_auto
    have Hdrop2 : sint.nat (i + W64 2) = sint.nat i + 2 := by word
    by_cases hd : c = W8 120 ∨ c = W8 88
    · -- `%x` or `%X`
      rcases hd with h | h
      · subst h
        simp only [_root_.decide_true]
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
        wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro _
          rw [Hdrop, Hdrop2]
          refine ⟨by simp (config := { decide := true }) [parseHexVerb] <;> rfl, by word, by word, by word,
            by word⟩
        · ipureintro; intro h; cases h
      · subst h
        rw [decide_eq_false (by decide)]
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
        wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro _
          rw [Hdrop, Hdrop2]
          refine ⟨by simp (config := { decide := true }) [parseHexVerb] <;> rfl, by word, by word, by word,
            by word⟩
        · ipureintro; intro h; cases h
    · rw [not_or] at hd
      rw [decide_eq_false hd.1]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
      wp_auto
      rw [decide_eq_false hd.2]
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
      rw [decide_eq_true Hif]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
      wp_auto
      by_cases h0 : c = W8 48
      · subst h0
        simp only [_root_.decide_true]
        wp_auto
        ihave IH : iprop(∃ (jv wv : w64) (Wn : Nat),
            "j" ∷ j_ptr ↦ jv ∗
            "width" ∷ width_ptr ↦ wv ∗
            "%Hinv" ∷ ⌜sint.Z wv = Wn ∧ Wn ≤ 10000009 ∧ sint.Z i + 2 ≤ sint.Z jv ∧
              sint.Z jv ≤ format.length ∧
              scanWidth 0 (format.drop (sint.nat i + 2)) =
                scanWidth Wn (format.drop (sint.nat jv))⌝) $$ [j width]
        · iexists _, _, 0
          iframe
          ipureintro
          refine ⟨rfl, by omega, by word, by word, by rw [Hdrop2]⟩
        wp_for IH
        obtain ⟨HWn, HWb, Hj1, Hj2, Hscan⟩ := Hinv
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
        wp_if_destruct
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [List.drop_eq_nil_of_le (by word)]; rfl
        rotate_right
        have Hjlt : sint.nat jv < format.length := by word
        obtain ⟨cj, Hcj, Hdropj⟩ : ∃ cj, format[sint.nat jv]? = some cj ∧
            format.drop (sint.nat jv) = cj :: format.drop (sint.nat jv + 1) :=
          ⟨_, List.getElem?_eq_getElem Hjlt, List.drop_eq_getElem_cons Hjlt⟩
        rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hcj]
        wp_auto
        wp_if_destruct
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [Hdropj, scanWidth, ite_eq_right (by rintro ⟨h1, -, -⟩; apply Hif; word)]
        rotate_right
        rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hcj]
        wp_auto
        wp_if_destruct
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [Hdropj, scanWidth, ite_eq_right (by rintro ⟨-, h2, -⟩; apply Hif; word)]
        rotate_right
        by_cases Hwle : sint.Z wv ≤ sint.Z (W64 1000000)
        rotate_left
        have Hexit : scanWidth Wn (format.drop (sint.nat jv)) =
            (Wn, format.drop (sint.nat jv)) := by
          rw [Hdropj, scanWidth, ite_eq_right (by rintro ⟨-, -, h3⟩; apply Hwle; word)]
        simp only [decide_eq_false Hwle, Bool.false_eq_true, ↓reduceIte]
        rotate_right
        simp only [decide_eq_true Hwle, ↓reduceIte]
        -- a digit: the loop goes on
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hcj]
        wp_auto
        wp_for_post
        iframe
        iexists _, _, Wn * 10 + (uint.nat cj - 48)
        iframe
        ipureintro
        refine ⟨by word, by word, by word, by word, ?_⟩
        rw [Hscan, Hdropj, scanWidth, ite_eq_left ⟨by word, by word, by word⟩,
          show sint.nat (jv + W64 1) = sint.nat jv + 1 by word]
        -- the end of the width: the four ways out of the loop
        all_goals
          have Hsc : scanWidth 0 (format.drop (sint.nat i + 2)) =
              (Wn, format.drop (sint.nat jv)) := Hscan.trans Hexit
          have Hparse : parseHexVerb (format.drop (sint.nat i + 1)) =
              (match format.drop (sint.nat jv) with
                | d :: rest =>
                  if (d :: rest).length < (format.drop (sint.nat i + 2)).length ∧
                    (d = W8 120 ∨ d = W8 88) ∧ Wn ≤ 1000000 then some (decide (d = W8 88), Wn, rest)
                  else none
                | [] => none) := by
            rw [Hdrop, parseHexVerb, ite_eq_right (by rintro (h | h) <;> simp_all),
              ite_eq_left rfl, Hsc]
            generalize format.drop (sint.nat jv) = l
            cases l <;> rfl
          clear Hexit Hscan Hsc
          (try wp_auto)
          wp_if_destruct
          · -- a digit was read
            wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
            wp_if_destruct
            · have Hk : sint.nat jv < format.length := by word
              obtain ⟨ck, Hck, Hdropk⟩ : ∃ ck, format[sint.nat jv]? = some ck ∧
                  format.drop (sint.nat jv) = ck :: format.drop (sint.nat jv + 1) :=
                ⟨_, List.getElem?_eq_getElem Hk, List.drop_eq_getElem_cons Hk⟩
              rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hck]
              wp_auto
              by_cases hck : ck = W8 120 ∨ ck = W8 88
              · rcases hck with hck | hck
                · subst hck
                  simp only [_root_.decide_true]
                  wp_auto
                  by_cases Hwle' : sint.Z wv ≤ sint.Z (W64 1000000)
                  · simp only [decide_eq_true Hwle']
                    wp_auto
                    rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hck]
                    wp_auto
                    iapply HΦ
                    isplitl []
                    · ipureintro; intro _
                      refine ⟨?_, by word, by word, by word, by word⟩
                      rw [Hparse, Hdropk]
                      dsimp only
                      rw [ite_eq_left ⟨by simp; word, by decide, by word⟩,
                        show sint.nat (jv + W64 1) = sint.nat jv + 1 by word,
                        show sint.nat wv = Wn by word]
                      try simp (config := { decide := true })
                    · ipureintro; intro h; cases h
                  · simp only [decide_eq_false Hwle']
                    wp_auto
                    iapply HΦ
                    isplitl []
                    · ipureintro; intro h; cases h
                    · ipureintro; intro _
                      rw [Hparse, Hdropk]
                      dsimp only
                      rw [ite_eq_right (by rintro ⟨-, -, h⟩; apply Hwle'; word)]
                · subst hck
                  rw [decide_eq_false (by decide)]
                  wp_auto
                  rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hck]
                  wp_auto
                  by_cases Hwle' : sint.Z wv ≤ sint.Z (W64 1000000)
                  · simp only [decide_eq_true Hwle']
                    wp_auto
                    rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hck]
                    wp_auto
                    iapply HΦ
                    isplitl []
                    · ipureintro; intro _
                      refine ⟨?_, by word, by word, by word, by word⟩
                      rw [Hparse, Hdropk]
                      dsimp only
                      rw [ite_eq_left ⟨by simp; word, by decide, by word⟩,
                        show sint.nat (jv + W64 1) = sint.nat jv + 1 by word,
                        show sint.nat wv = Wn by word]
                      try simp (config := { decide := true })
                    · ipureintro; intro h; cases h
                  · simp only [decide_eq_false Hwle']
                    wp_auto
                    iapply HΦ
                    isplitl []
                    · ipureintro; intro h; cases h
                    · ipureintro; intro _
                      rw [Hparse, Hdropk]
                      dsimp only
                      rw [ite_eq_right (by rintro ⟨-, -, h⟩; apply Hwle'; word)]
              · rw [not_or] at hck
                rw [decide_eq_false hck.1]
                wp_auto
                rw [ite_eq_left (show 0 ≤ sint.Z jv by word), Hck]
                wp_auto
                rw [decide_eq_false hck.2]
                wp_auto
                iapply HΦ
                isplitl []
                · ipureintro; intro h; cases h
                · ipureintro; intro _
                  rw [Hparse, Hdropk]
                  dsimp only
                  rw [ite_eq_right (by rintro ⟨-, h | h, -⟩ <;> simp_all)]
            · iapply HΦ
              isplitl []
              · ipureintro; intro h; cases h
              · ipureintro; intro _
                rw [Hparse, List.drop_eq_nil_of_le (by word)]
          · -- no digit
            iapply HΦ
            isplitl []
            · ipureintro; intro h; cases h
            · ipureintro; intro _
              rw [Hparse, show sint.nat jv = sint.nat i + 2 by word]
              split
              · rw [ite_eq_right (by rintro ⟨h, -, -⟩; simp_all)]
              · rfl
      · rw [decide_eq_false h0]
        wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro h; cases h
        · ipureintro; intro _
          rw [Hdrop]
          simp only [parseHexVerb, hd.1, hd.2, h0, _root_.or_self, ↓reduceIte]
  · -- a trailing `%`
    have Hnil : format.drop (sint.nat i + 1) = [] := List.drop_eq_nil_of_le (by word)
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
    wp_if_destruct
    · exfalso; word
    · iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _; rw [Hnil]; rfl


set_option maxRecDepth 100000 in
/-- The helper `fmt.intArg` of the model of `Sprintf`: the sign and magnitude of the integer an
argument holds, if its dynamic type is one of Go's integer types. -/
theorem wp_intArg (x : GoInterface) (Hx : ∀ ii, x = interface.ok ii → ArgWf ii) :
    {{ (True : IProp GF) }}
      (App (Val (@! intArg)) (Val #x))
    {{ (neg : Bool) (mag : w64) (ok : Bool), RET (PairV (PairV #neg #mag) #ok);
        ⌜ok = true → ∃ ii, x = interface.ok ii ∧ IntArgValue ii (signedValue neg mag) ∧
          (neg = true → uint.Z mag ≠ 0)⌝ ∗
        ⌜ok = false → ∀ ii, x = interface.ok ii → ¬ IsIntType ii.ty⌝ }} := by
  wp_start
  wp_auto
  cases x with
  | nil =>
    wp_auto
    iapply HΦ
    isplitl []
    · ipureintro; simp
    · ipureintro; intro _ ii h; cases h
  | ok ii =>
    obtain ⟨ty, v⟩ := ii
    wp_auto
    by_cases h1 : ty = go.int
    · subst h1
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [h1, ↓reduceIte, decide_false]
    wp_auto
    by_cases h2 : ty = go.int64
    · subst h2
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int64 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [h2, ↓reduceIte, decide_false]
    wp_auto
    by_cases h3 : ty = go.int32
    · subst h3
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int32 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [h3, ↓reduceIte, decide_false]
    wp_auto
    by_cases h4 : ty = go.int16
    · subst h4
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int16 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [h4, ↓reduceIte, decide_false]
    wp_auto
    by_cases h5 : ty = go.int8
    · subst h5
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int8 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [h5, ↓reduceIte, decide_false]
    wp_auto
    by_cases h6 : ty = go.uint
    · subst h6
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [h6, ↓reduceIte, decide_false]
    wp_auto
    by_cases h7 : ty = go.uint64
    · subst h7
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint64 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [h7, ↓reduceIte, decide_false]
    wp_auto
    by_cases h8 : ty = go.uint32
    · subst h8
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint32 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [h8, ↓reduceIte, decide_false]
    wp_auto
    by_cases h9 : ty = go.uint16
    · subst h9
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint16 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [h9, ↓reduceIte, decide_false]
    wp_auto
    by_cases h10 : ty = go.uint8
    · subst h10
      obtain ⟨z, hz⟩ := (Hx _ rfl).2.1 (Or.inl (by simp [IsIntType]))
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint8 hz
      simp only [↓reduceIte, _root_.decide_true]
      wp_auto
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [h10, ↓reduceIte, decide_false]
    wp_auto
    iapply HΦ
    isplitl []
    · ipureintro; intro h; cases h
    · ipureintro
      intro _ ii h
      cases h
      simp only [IsIntType, not_or]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem tsc_method1 (t : go.GoType) (m : GoString) (sig : go.signature) :
    go.typeSetContains t (go.InterfaceType [go.MethodElem m sig]) =
      decide (methodSet t !! m = some sig) := by
  rw [go.typeSetContains_underlying]
  simp [go.typeSetElemsContains, go.typeSetElemContains]

theorem tsc_error (t : go.GoType) :
    go.typeSetContains t go.error =
      decide (methodSet t !! go!"Error" = some (go.Signature [] false [go.string])) :=
  tsc_method1 t _ _

/-- Each of Go's ten integer types is its own underlying type. -/
theorem underlying_intType (u : go.GoType) (h : IsIntType u) : underlying u = u := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact go.is_underlying

/-- A predeclared basic type has no methods. -/
theorem noFmtMethods_basic (t : go.GoType) (h : IsBasicType t) : NoFmtMethods t := by
  rcases h with rfl | rfl | h | rfl | rfl | rfl
  all_goals try exact NoFmtMethods.of_methodSetIs_nil _
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact NoFmtMethods.of_methodSetIs_nil _

/-- A well-formed argument whose type's underlying type is the integer type `u` holds an integer,
which is its value read at `u`. -/
theorem argWf_value {ty u : go.GoType} {v : val} (H : ArgWf ⟨ty, v⟩) (hu : underlying ty = u)
    (hi : IsIntType u) : ∃ z, IntArgValue ⟨ty, v⟩ z ∧ IntArgValue (interface.mk u v) z := by
  have hm : NoFmtMethods ty := by
    rcases H.2.2 with hb | (h | ⟨-, h⟩) | ⟨hs, -⟩
    · exact noFmtMethods_basic _ hb
    · exact noFmtMethods_basic _ (Or.inr (Or.inr (Or.inl h)))
    · exact h
    · exfalso
      rcases hs with rfl | ⟨-, hs, -⟩
      · rw [go.is_underlying] at hu; subst hu; exact not_isIntType_string hi
      · rw [hs] at hu; subst hu; exact not_isIntType_string hi
  obtain ⟨z, hz⟩ := H.2.1 (Or.inr ⟨hu ▸ hi, hm⟩)
  refine ⟨z, hz, ?_⟩
  have := hz.underlying_inv underlying_intType
  rw [hu] at this
  exact this

theorem not_noFmtMethods_of {t : go.GoType} {m : GoString} {sig : go.signature}
    (hm : m = go!"Format" ∨ m = go!"Error" ∨ m = go!"String")
    (h : go.typeSetContains t (go.InterfaceType [go.MethodElem m sig]) = true) :
    ¬ NoFmtMethods t := by
  rw [tsc_method1] at h
  have h := of_decide_eq_true h
  rintro ⟨h1, -, h3, h4⟩
  rcases hm with rfl | rfl | rfl
  · rw [h1] at h; cases h
  · rw [h3] at h; cases h
  · rw [h4] at h; cases h

/-- The helper `fmt.namedIntArg` of the model of `Sprintf`: the integer an argument of a type
whose underlying type is an integer type and that implements none of `fmt.Formatter`,
`fmt.Stringer` and `error` holds. -/
theorem wp_namedIntArg (x : GoInterface) (Hx : ∀ ii, x = interface.ok ii → ArgWf ii) :
    {{ (True : IProp GF) }}
      (App (Val (@! namedIntArg)) (Val #x))
    {{ (neg : Bool) (mag : w64) (ok : Bool), RET (PairV (PairV #neg #mag) #ok);
        ⌜ok = true → ∃ ii, x = interface.ok ii ∧ IntArgValue ii (signedValue neg mag) ∧
          (neg = true → uint.Z mag ≠ 0)⌝ ∗
        ⌜ok = false → ∀ ii, x = interface.ok ii →
          ¬ (IsIntType (underlying ii.ty) ∧ NoFmtMethods ii.ty)⌝ }} := by
  wp_start
  wp_auto_kind
  cases x with
  | nil =>
    wp_auto_kind
    iapply HΦ
    isplitl []
    · ipureintro; simp
    · ipureintro; intro _ ii h; cases h
  | ok ii =>
    obtain ⟨ty, v⟩ := ii
    simp only [State_ty_eq]
    by_cases hF : go.typeSetContains ty (go.InterfaceType [go.MethodElem go!"Format"
        (go.Signature [go.Named go!"fmt.State" [], go.rune] false [])]) = true
    · simp only [hF, ↓reduceIte]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _ ii h; cases h
        exact fun ⟨_, hm⟩ => not_noFmtMethods_of (.inl rfl) hF hm
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    wp_auto_kind
    by_cases hS : go.typeSetContains ty (go.InterfaceType [go.MethodElem go!"String"
        (go.Signature [] false [go.string])]) = true
    · rw [hS]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _ ii h; cases h
        exact fun ⟨_, hm⟩ => not_noFmtMethods_of (.inr (.inr rfl)) hS hm
    rw [Bool.not_eq_true] at hS
    rw [hS]
    wp_auto_kind
    by_cases hE : go.typeSetContains ty go.error = true
    · simp only [hE, ↓reduceIte]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _ ii h; cases h
        exact fun ⟨_, hm⟩ => not_noFmtMethods_of (.inr (.inl rfl)) hE hm
    simp only [hE, Bool.false_eq_true, ↓reduceIte]
    wp_auto_kind
    by_cases hu1 : underlying ty = go.int
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu1 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int hz'
      simp only [hu1, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [hu1, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu2 : underlying ty = go.int64
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu2 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int64 hz'
      simp only [hu2, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [hu2, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu3 : underlying ty = go.int32
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu3 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int32 hz'
      simp only [hu3, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [hu3, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu4 : underlying ty = go.int16
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu4 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int16 hz'
      simp only [hu4, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [hu4, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu5 : underlying ty = go.int8
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu5 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_int8 hz'
      simp only [hu5, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      wp_if_destruct
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [↓reduceIte] <;> word), fun _ => by word⟩
        · ipureintro; intro h; cases h
      · iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
            fun h => by cases h⟩
        · ipureintro; intro h; cases h
    simp only [hu5, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu6 : underlying ty = go.uint
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu6 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint hz'
      simp only [hu6, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [hu6, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu7 : underlying ty = go.uint64
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu7 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint64 hz'
      simp only [hu7, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [hu7, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu8 : underlying ty = go.uint32
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu8 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint32 hz'
      simp only [hu8, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [hu8, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu9 : underlying ty = go.uint16
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu9 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint16 hz'
      simp only [hu9, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [hu9, ↓reduceIte, decide_false]
    wp_auto_kind
    by_cases hu10 : underlying ty = go.uint8
    · obtain ⟨z, hz, hz'⟩ := argWf_value (Hx _ rfl) hu10 (by simp [IsIntType])
      obtain ⟨n, rfl, rfl⟩ := IntArgValue.of_uint8 hz'
      simp only [hu10, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro _
        exact ⟨_, rfl, hz.cast (by unfold signedValue; simp only [Bool.false_eq_true, ↓reduceIte] <;> word),
          fun h => by cases h⟩
      · ipureintro; intro h; cases h
    simp only [hu10, ↓reduceIte, decide_false]
    wp_auto_kind
    iapply HΦ
    isplitl []
    · ipureintro; intro h; cases h
    · ipureintro
      intro _ ii h
      cases h
      rintro ⟨hi, -⟩
      simp only [IsIntType] at hi
      rcases hi with h | h | h | h | h | h | h | h | h | h <;> simp_all

/-- The helper `fmt.anyIntArg` of the model of `Sprintf`: the integer an argument of one of Go's
integer types, or of a named integer type without formatting methods, holds. -/
theorem wp_anyIntArg (x : GoInterface) (Hx : ∀ ii, x = interface.ok ii → ArgWf ii) :
    {{ (True : IProp GF) }}
      (App (Val (@! anyIntArg)) (Val #x))
    {{ (neg : Bool) (mag : w64) (ok : Bool), RET (PairV (PairV #neg #mag) #ok);
        ⌜ok = true → ∃ ii, x = interface.ok ii ∧ IntArgValue ii (signedValue neg mag) ∧
          (neg = true → uint.Z mag ≠ 0)⌝ ∗
        ⌜ok = false → ∀ ii, x = interface.ok ii → ¬ IsIntArgType ii.ty⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_intArg x Hx as %neg %mag %ok ⟨%Ha1, %Ha2⟩
  cases ok
  · wp_auto
    wp_apply wp_namedIntArg x Hx as %neg' %mag' %ok' ⟨%Hb1, %Hb2⟩
    iapply HΦ
    ipureintro
    refine ⟨Hb1, fun hf ii hx => ?_⟩
    rintro (h | h)
    · exact Ha2 rfl ii hx h
    · exact Hb2 hf ii hx h
  · wp_auto
    iapply HΦ
    ipureintro
    exact ⟨fun _ => Ha1 rfl, fun h => by cases h⟩

/-- A well-formed argument whose type's underlying type is `string` holds a string. -/
theorem argWf_str_value {ty : go.GoType} {v : val} (H : ArgWf ⟨ty, v⟩)
    (hu : underlying ty = go.string) : ∃ x : GoString, StrArgValue ⟨ty, v⟩ x := by
  by_cases hs : ty = go.string
  · obtain ⟨x, hx⟩ := H.1 hs
    exact ⟨x, Or.inl hs, hx⟩
  rcases H.2.2 with hb | (hi | ⟨hi, -⟩) | ⟨hst, x, hx⟩
  · exfalso
    rcases hb with h | h | h | h | h | h
    · exact hs h
    · subst h; rw [go.is_underlying] at hu; simp [go.bool, go.string] at hu
    · rw [underlying_intType _ h] at hu; exact hs hu
    · subst h; rw [go.is_underlying] at hu; simp [go.uintptr, go.string] at hu
    · subst h; rw [go.is_underlying] at hu; simp [go.float32, go.string] at hu
    · subst h; rw [go.is_underlying] at hu; simp [go.float64, go.string] at hu
  · exact absurd (by rw [underlying_intType _ hi] at hu; exact hu) hs
  · rw [hu] at hi; exact absurd hi not_isIntType_string
  · exact ⟨x, hst, hx⟩

theorem not_isStrArgType_of {t : go.GoType} {m : GoString} {sig : go.signature}
    (hm : m = go!"Format" ∨ m = go!"Error" ∨ m = go!"String")
    (h : go.typeSetContains t (go.InterfaceType [go.MethodElem m sig]) = true) :
    ¬ IsStrArgType t := by
  rintro (rfl | ⟨-, -, hnm⟩)
  · exact not_noFmtMethods_of hm h (noFmtMethods_basic _ (Or.inl rfl))
  · exact not_noFmtMethods_of hm h hnm

/-- The helper `fmt.strArg` of the model of `Sprintf`: the string an argument of type `string`,
or of a named string type without formatting methods, holds. -/
theorem wp_strArg (x : GoInterface) (Hx : ∀ ii, x = interface.ok ii → ArgWf ii) :
    {{ (True : IProp GF) }}
      (App (Val (@! strArg)) (Val #x))
    {{ (s : GoString) (ok : Bool), RET (PairV #s #ok);
        ⌜ok = true → ∃ ii, x = interface.ok ii ∧ StrArgValue ii s⌝ ∗
        ⌜ok = false → ∀ ii, x = interface.ok ii → ¬ IsStrArgType ii.ty⌝ }} := by
  wp_start
  wp_auto_kind
  cases x with
  | nil =>
    wp_auto_kind
    iapply HΦ
    isplitl []
    · ipureintro; simp
    · ipureintro; intro _ ii h; cases h
  | ok ii =>
    obtain ⟨ty, v⟩ := ii
    simp only [State_ty_eq]
    by_cases hF : go.typeSetContains ty (go.InterfaceType [go.MethodElem go!"Format"
        (go.Signature [go.Named go!"fmt.State" [], go.rune] false [])]) = true
    · simp only [hF, ↓reduceIte]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _ ii h; cases h
        exact not_isStrArgType_of (.inl rfl) hF
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    wp_auto_kind
    by_cases hS : go.typeSetContains ty (go.InterfaceType [go.MethodElem go!"String"
        (go.Signature [] false [go.string])]) = true
    · rw [hS]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _ ii h; cases h
        exact not_isStrArgType_of (.inr (.inr rfl)) hS
    rw [Bool.not_eq_true] at hS
    rw [hS]
    wp_auto_kind
    by_cases hE : go.typeSetContains ty go.error = true
    · simp only [hE]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _ ii h; cases h
        exact not_isStrArgType_of (.inr (.inl rfl)) hE
    simp only [hE]
    wp_auto_kind
    by_cases hu : underlying ty = go.string
    · obtain ⟨s, hs⟩ := argWf_str_value (Hx _ rfl) hu
      have hv : v = #s := hs.2
      subst hv
      simp only [hu, ↓reduceIte, _root_.decide_true]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro _; exact ⟨_, rfl, hs⟩
      · ipureintro; intro h; cases h
    · simp only [hu, ↓reduceIte, decide_false]
      wp_auto_kind
      iapply HΦ
      isplitl []
      · ipureintro; intro h; cases h
      · ipureintro; intro _ ii h; cases h
        rintro (rfl | ⟨-, h, -⟩)
        · exact hu go.is_underlying
        · exact hu h

omit [GooseSemantics] in
theorem not_simpleDirective (f : GoString) (x : GoInterface) (args : List GoInterface)
    (h1 : f.head? ≠ some (W8 37))
    (h2 : (f.head? ≠ some (W8 115) ∧ f.head? ≠ some (W8 118)) ∨
      ∀ ii, x = interface.ok ii → ¬ IsStrArgType ii.ty)
    (h3 : parseIntVerb f = none ∨ ∀ ii, x = interface.ok ii → ¬ IsIntArgType ii.ty)
    (h4 : parseHexVerb f = none ∨ ∀ ii, x = interface.ok ii → ¬ IsIntArgType ii.ty) :
    ¬ SimpleDirective f (x :: args) := by
  cases f with
  | nil => simp [SimpleDirective]
  | cons c f =>
    simp only [SimpleDirective, List.cons.injEq]
    rintro (h | ⟨hc, ii, rest, ⟨rfl, -⟩, hty⟩ | ⟨hp, ii, rest, ⟨rfl, -⟩, hty⟩ |
      ⟨hx, ii, rest, ⟨rfl, -⟩, hty⟩)
    · exact h1 (by simp [h])
    · rcases h2 with ⟨h2s, h2v⟩ | h2
      · rcases hc with hc | hc
        · exact h2s (by simp [hc])
        · exact h2v (by simp [hc])
      · exact h2 ii rfl hty
    · rcases h3 with h3 | h3
      · rw [h3] at hp; simp at hp
      · exact h3 ii rfl hty
    · rcases h4 with h4 | h4
      · rw [h4] at hx; simp at hx
      · exact h4 ii rfl hty

omit [GooseSemantics] in
theorem not_simpleDirective_nil (f : GoString) (h : f.head? ≠ some (W8 37)) :
    ¬ SimpleDirective f [] := by
  cases f with
  | nil => simp [SimpleDirective]
  | cons c f =>
    simp only [SimpleDirective]
    rintro (h' | ⟨-, ii, rest, h', -⟩ | ⟨-, ii, rest, h', -⟩ | ⟨-, ii, rest, h', -⟩)
    · exact h (by simp [h'])
    · cases h'
    · cases h'
    · cases h'

/-- The helper `fmt.formatArg` of the model of `Sprintf`: at the `%` at index `i` of `format`, the
output of the directive for the argument `x` and the index after it, if the model formats it. -/
theorem wp_formatArg (B : GoInterface → Option Lent) (format : GoString) (i : w64) (x : GoInterface)
    (Hi : 0 ≤ sint.Z i ∧ sint.Z i < (format.length : Int))
    (Hx : ((format.drop (sint.nat i + 1)).head? = some (W8 115) ∨
        (format.drop (sint.nat i + 1)).head? = some (W8 118) ∨
        (parseHexVerb (format.drop (sint.nat i + 1))).isSome ∨
        (parseIntVerb (format.drop (sint.nat i + 1))).isSome) →
      ∀ ii, x = interface.ok ii → ArgWf ii) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! formatArg)) (Val #format)) (Val #i)) (Val #x))
    {{ (s : GoString) (next : w64) (ok : Bool), RET (PairV (PairV #s #next) #ok);
        ⌜ok = true → sint.Z i + 1 < sint.Z next ∧ sint.Z next ≤ (format.length : Int) ∧
          (∀ args r, SprintfOutB B (format.drop (sint.nat next)) args r →
            SprintfOutB B (W8 37 :: format.drop (sint.nat i + 1)) (x :: args) (s ++ r)) ∧
          AuxStep format (sint.nat i) (sint.nat next)⌝ ∗
        ⌜ok = false → (format.drop (sint.nat i + 1)).head? ≠ some (W8 37) →
          ∀ args, ¬ SimpleDirective (format.drop (sint.nat i + 1)) (x :: args)⌝ }} := by
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hflen
  wp_if_destruct
  · have Hlt : sint.nat i + 1 < format.length := by word
    have Hdrop2 : sint.nat (i + W64 2) = sint.nat i + 2 := by word
    obtain ⟨c, Hc, Hdrop⟩ : ∃ c, format[sint.nat i + 1]? = some c ∧
        format.drop (sint.nat i + 1) = c :: format.drop (sint.nat i + 2) :=
      ⟨_, List.getElem?_eq_getElem Hlt, List.drop_eq_getElem_cons Hlt⟩
    have Hidx : format[sint.nat (i + W64 1)]? = some c := by
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]; exact Hc
    rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
    wp_auto
    by_cases hs : c = W8 115
    · -- `%s`
      subst hs
      simp only [_root_.decide_true]
      have Hnp : parseIntVerb (format.drop (sint.nat i + 1)) = none := by
        rw [Hdrop]; simp [parseIntVerb]
      have Hnx : parseHexVerb (format.drop (sint.nat i + 1)) = none := by
        rw [Hdrop]; simp [parseHexVerb]
      wp_auto
      wp_apply wp_strArg x (Hx (.inl (by rw [Hdrop]; rfl))) as %sx %oks ⟨%Hs1, %Hs2⟩
      cases oks
      · iapply HΦ
        isplitl []
        · ipureintro; intro h; cases h
        · ipureintro; intro _ hp args
          exact not_simpleDirective _ _ _ hp (.inr (Hs2 rfl)) (.inl Hnp) (.inl Hnx)
      · obtain ⟨ii, rfl, Hval⟩ := Hs1 rfl
        iapply HΦ
        isplitl []
        · ipureintro; intro _
          refine ⟨by word, by word, fun args r hr => ?_,
            auxStep_simple format _ _ (W8 115) (.inl rfl) (by rw [Hdrop, Hdrop2])⟩
          rw [Hdrop2] at hr
          rw [Hdrop]
          exact SprintfOutB.str _ _ _ _ _ Hval hr
        · ipureintro; intro h; cases h
    · rw [decide_eq_false hs]
      wp_auto
      have Hns : (format.drop (sint.nat i + 1)).head? ≠ some (W8 115) := by
        rw [Hdrop]; simpa using hs
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
      rw [decide_eq_true Hif]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z (i + W64 1) by word), Hidx]
      wp_auto
      -- `%v` of a `string`, else fall through to the integer directives with `H2`
      by_cases hv : c = W8 118
      · rw [decide_eq_true hv]
        wp_auto
        wp_apply wp_strArg x (Hx (.inr (.inl (by rw [Hdrop, hv]; rfl)))) as %sx %oks ⟨%Hs1, %Hs2⟩
        cases oks
        · wp_auto
          have H2 : ((format.drop (sint.nat i + 1)).head? ≠ some (W8 115) ∧
              (format.drop (sint.nat i + 1)).head? ≠ some (W8 118)) ∨
              ∀ ii, x = interface.ok ii → ¬ IsStrArgType ii.ty :=
            .inr (Hs2 rfl)
          wp_apply wp_hexVerb format i Hi as %hw %hup %hnext %hok ⟨%Hh1, %Hh2⟩
          cases hok
          · have Hnx : parseHexVerb (format.drop (sint.nat i + 1)) = none := Hh2 rfl
            wp_auto
            wp_apply wp_intVerb format i Hi as %w %next %ok ⟨%Hv1, %Hv2⟩
            cases ok
            · wp_auto
              iapply HΦ
              isplitl []
              · ipureintro; intro h; cases h
              · ipureintro; intro _ hp args
                exact not_simpleDirective _ _ _ hp H2 (.inl (Hv2 rfl)) (.inl Hnx)
            · obtain ⟨Hparse, Hw1, Hw2, Hn1, Hn2⟩ := Hv1 rfl
              wp_auto
              wp_apply wp_anyIntArg _ (Hx (.inr (.inr (.inr (by rw [Hparse]; rfl))))) as %neg %mag %ok2 ⟨%Ha1, %Ha2⟩
              cases ok2
              · wp_auto
                iapply HΦ
                isplitl []
                · ipureintro; intro h; cases h
                · ipureintro; intro _ hp args
                  exact not_simpleDirective _ _ _ hp H2 (.inr (Ha2 rfl)) (.inl Hnx)
              · obtain ⟨ii, hxi, Hval, Hmag⟩ := Ha1 rfl
                cases hxi
                wp_auto
                wp_apply wp_formatInt neg mag w Hmag ⟨Hw1, Hw2⟩
                iapply HΦ
                isplitl []
                · ipureintro; intro _
                  exact ⟨Hn1, Hn2, fun args r hr => SprintfOutB.int _ _ _ _ _ _ _ Hparse Hval hr,
                    auxStep_int format (sint.nat i) (sint.nat next) _ Hparse⟩
                · ipureintro; intro h; cases h
          · obtain ⟨Hhp, Hw1, Hw2, Hn1, Hn2⟩ := Hh1 rfl
            have Hnp : parseIntVerb (format.drop (sint.nat i + 1)) = none := by
              cases hpi : parseIntVerb (format.drop (sint.nat i + 1)) with
              | none => rfl
              | some pp => rw [parseHexVerb_none_of_parseIntVerb hpi] at Hhp; cases Hhp
            wp_auto
            wp_apply wp_anyIntArg _ (Hx (.inr (.inr (.inl (by rw [Hhp]; rfl))))) as %neg %mag %ok2 ⟨%Ha1, %Ha2⟩
            cases ok2
            · wp_auto
              iapply HΦ
              isplitl []
              · ipureintro; intro h; cases h
              · ipureintro; intro _ hp args
                exact not_simpleDirective _ _ _ hp H2 (.inl Hnp) (.inr (Ha2 rfl))
            · obtain ⟨ii, hxi, Hval, Hmag⟩ := Ha1 rfl
              cases hxi
              wp_auto
              wp_apply wp_formatHex neg mag hw hup Hmag ⟨Hw1, Hw2⟩
              iapply HΦ
              isplitl []
              · ipureintro; intro _
                exact ⟨Hn1, Hn2, fun args r hr => SprintfOutB.hex _ _ _ _ _ _ _ _ Hhp Hval hr,
                  auxStep_hex format (sint.nat i) (sint.nat hnext) _ _ Hhp⟩
              · ipureintro; intro h; cases h
        · obtain ⟨ii, rfl, Hval⟩ := Hs1 rfl
          wp_auto
          iapply HΦ
          isplitl []
          · ipureintro; intro _
            refine ⟨by word, by word, fun args r hr => ?_,
              auxStep_simple format _ _ (W8 118) (.inr (.inl rfl)) (by rw [Hdrop, Hdrop2, hv])⟩
            rw [Hdrop2] at hr
            rw [Hdrop, hv]
            exact SprintfOutB.strV _ _ _ _ _ Hval hr
          · ipureintro; intro h; cases h
      · rw [decide_eq_false hv]
        wp_auto
        have H2 : ((format.drop (sint.nat i + 1)).head? ≠ some (W8 115) ∧
            (format.drop (sint.nat i + 1)).head? ≠ some (W8 118)) ∨
            ∀ ii, x = interface.ok ii → ¬ IsStrArgType ii.ty :=
          .inl ⟨Hns, by rw [Hdrop]; simpa using hv⟩
        wp_apply wp_hexVerb format i Hi as %hw %hup %hnext %hok ⟨%Hh1, %Hh2⟩
        cases hok
        · have Hnx : parseHexVerb (format.drop (sint.nat i + 1)) = none := Hh2 rfl
          wp_auto
          wp_apply wp_intVerb format i Hi as %w %next %ok ⟨%Hv1, %Hv2⟩
          cases ok
          · wp_auto
            iapply HΦ
            isplitl []
            · ipureintro; intro h; cases h
            · ipureintro; intro _ hp args
              exact not_simpleDirective _ _ _ hp H2 (.inl (Hv2 rfl)) (.inl Hnx)
          · obtain ⟨Hparse, Hw1, Hw2, Hn1, Hn2⟩ := Hv1 rfl
            wp_auto
            wp_apply wp_anyIntArg _ (Hx (.inr (.inr (.inr (by rw [Hparse]; rfl))))) as %neg %mag %ok2 ⟨%Ha1, %Ha2⟩
            cases ok2
            · wp_auto
              iapply HΦ
              isplitl []
              · ipureintro; intro h; cases h
              · ipureintro; intro _ hp args
                exact not_simpleDirective _ _ _ hp H2 (.inr (Ha2 rfl)) (.inl Hnx)
            · obtain ⟨ii, hxi, Hval, Hmag⟩ := Ha1 rfl
              cases hxi
              wp_auto
              wp_apply wp_formatInt neg mag w Hmag ⟨Hw1, Hw2⟩
              iapply HΦ
              isplitl []
              · ipureintro; intro _
                exact ⟨Hn1, Hn2, fun args r hr => SprintfOutB.int _ _ _ _ _ _ _ Hparse Hval hr,
                  auxStep_int format (sint.nat i) (sint.nat next) _ Hparse⟩
              · ipureintro; intro h; cases h
        · obtain ⟨Hhp, Hw1, Hw2, Hn1, Hn2⟩ := Hh1 rfl
          have Hnp : parseIntVerb (format.drop (sint.nat i + 1)) = none := by
            cases hpi : parseIntVerb (format.drop (sint.nat i + 1)) with
            | none => rfl
            | some pp => rw [parseHexVerb_none_of_parseIntVerb hpi] at Hhp; cases Hhp
          wp_auto
          wp_apply wp_anyIntArg _ (Hx (.inr (.inr (.inl (by rw [Hhp]; rfl))))) as %neg %mag %ok2 ⟨%Ha1, %Ha2⟩
          cases ok2
          · wp_auto
            iapply HΦ
            isplitl []
            · ipureintro; intro h; cases h
            · ipureintro; intro _ hp args
              exact not_simpleDirective _ _ _ hp H2 (.inl Hnp) (.inr (Ha2 rfl))
          · obtain ⟨ii, hxi, Hval, Hmag⟩ := Ha1 rfl
            cases hxi
            wp_auto
            wp_apply wp_formatHex neg mag hw hup Hmag ⟨Hw1, Hw2⟩
            iapply HΦ
            isplitl []
            · ipureintro; intro _
              exact ⟨Hn1, Hn2, fun args r hr => SprintfOutB.hex _ _ _ _ _ _ _ _ Hhp Hval hr,
                auxStep_hex format (sint.nat i) (sint.nat hnext) _ _ Hhp⟩
            · ipureintro; intro h; cases h

  · (try wp_auto)
    have H2 : ((format.drop (sint.nat i + 1)).head? ≠ some (W8 115) ∧
        (format.drop (sint.nat i + 1)).head? ≠ some (W8 118)) ∨
        ∀ ii, x = interface.ok ii → ¬ IsStrArgType ii.ty := by
      left; rw [List.drop_eq_nil_of_le (by word)]; simp
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
    wp_if_destruct
    · exfalso; word
    wp_apply wp_hexVerb format i Hi as %hw %hup %hnext %hok ⟨%Hh1, %Hh2⟩
    cases hok
    · have Hnx : parseHexVerb (format.drop (sint.nat i + 1)) = none := Hh2 rfl
      wp_auto
      wp_apply wp_intVerb format i Hi as %w %next %ok ⟨%Hv1, %Hv2⟩
      cases ok
      · wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro h; cases h
        · ipureintro; intro _ hp args
          exact not_simpleDirective _ _ _ hp H2 (.inl (Hv2 rfl)) (.inl Hnx)
      · obtain ⟨Hparse, Hw1, Hw2, Hn1, Hn2⟩ := Hv1 rfl
        wp_auto
        wp_apply wp_anyIntArg _ (Hx (.inr (.inr (.inr (by rw [Hparse]; rfl))))) as %neg %mag %ok2 ⟨%Ha1, %Ha2⟩
        cases ok2
        · wp_auto
          iapply HΦ
          isplitl []
          · ipureintro; intro h; cases h
          · ipureintro; intro _ hp args
            exact not_simpleDirective _ _ _ hp H2 (.inr (Ha2 rfl)) (.inl Hnx)
        · obtain ⟨ii, hxi, Hval, Hmag⟩ := Ha1 rfl
          cases hxi
          wp_auto
          wp_apply wp_formatInt neg mag w Hmag ⟨Hw1, Hw2⟩
          iapply HΦ
          isplitl []
          · ipureintro; intro _
            exact ⟨Hn1, Hn2, fun args r hr => SprintfOutB.int _ _ _ _ _ _ _ Hparse Hval hr,
              auxStep_int format (sint.nat i) (sint.nat next) _ Hparse⟩
          · ipureintro; intro h; cases h
    · obtain ⟨Hhp, Hw1, Hw2, Hn1, Hn2⟩ := Hh1 rfl
      have Hnp : parseIntVerb (format.drop (sint.nat i + 1)) = none := by
        cases hpi : parseIntVerb (format.drop (sint.nat i + 1)) with
        | none => rfl
        | some pp => rw [parseHexVerb_none_of_parseIntVerb hpi] at Hhp; cases Hhp
      wp_auto
      wp_apply wp_anyIntArg _ (Hx (.inr (.inr (.inl (by rw [Hhp]; rfl))))) as %neg %mag %ok2 ⟨%Ha1, %Ha2⟩
      cases ok2
      · wp_auto
        iapply HΦ
        isplitl []
        · ipureintro; intro h; cases h
        · ipureintro; intro _ hp args
          exact not_simpleDirective _ _ _ hp H2 (.inl Hnp) (.inr (Ha2 rfl))
      · obtain ⟨ii, hxi, Hval, Hmag⟩ := Ha1 rfl
        cases hxi
        wp_auto
        wp_apply wp_formatHex neg mag hw hup Hmag ⟨Hw1, Hw2⟩
        iapply HΦ
        isplitl []
        · ipureintro; intro _
          exact ⟨Hn1, Hn2, fun args r hr => SprintfOutB.hex _ _ _ _ _ _ _ _ Hhp Hval hr,
            auxStep_hex format (sint.nat i) (sint.nat hnext) _ _ Hhp⟩
        · ipureintro; intro h; cases h

end wps

end fmt

end Perennial
