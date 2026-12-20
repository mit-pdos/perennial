/-
Results derived from the linked math/big proofs.
-/
module

public import Perennial.Proof.math.big.Link
public import Perennial.Proof.math.big.EuclideanShares
public import Perennial.Proof.math.big.FixedDigits
public import Perennial.Proof.math.big.DecimalRoundtrip
public import Perennial.Proof.math.big.SmallPrimes

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- `(*Int).Int64` (`math.big.Int.wp_Int64`, under its old name). -/
theorem math.big.wp_Int64 : math.big.Int.Int64.spec (GF := GF) (hG := hG) :=
  math.big.Int.wp_Int64

/-- Every encoding returned by a non-nil receiver's GobEncode restores
the original integer, including the canonical representation of zero. -/
theorem math.big.Int.wp_GobDecode_encoded (p : Loc) (old x : _root_.Int)
    (b : GoSlice) (bs : List w8) (dq : DFrac) (h : gobEncoding x bs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p old ∗ b ↦*{dq} bs }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"GobDecode")) (Val #b))
    {{ RET #interface.nil; b ↦*{dq} bs ∗ ownInt p x }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hb⟩ HΦ
  wp_apply wp_GobDecode p old b bs dq $$ [$Hp $Hb] as %err ⟨Hb, H⟩
  rw [gob_roundtrip x bs h]
  simp only [ownGobValue_canonical]
  icases H with ⟨%he, Hp⟩
  subst err
  iapply HΦ
  iframe

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx package_sem in
/-- For an explicit base the choice of scanning algorithm is independent of the digits. -/
theorem math.big.ordinaryRadix.explicit {b : Nat} (pos : 0 < b) (h : ordinaryRadix b)
    (s : GoString) : ordinaryRadix (parseNumber b s).base := by
  by_cases empty : s = []
  · subst s; change ordinaryRadix 0; unfold ordinaryRadix; decide
  simp [parseNumber,empty,parseMagnitude,numberPrefix,Nat.ne_of_gt pos,h]

/-- SetString recovers the original integer from its signed radix representation,
for every explicit base from 2 through 62 except 2, 4 and 16. -/
theorem math.big.Int.wp_SetString_encoded (p : Loc) (old x : _root_.Int) (base : w64)
    (lo : 2 ≤ sint.Z base) (hi : sint.Z base ≤ 62) (ordinary : ordinaryRadix (sint.nat base))
    (len : (radixText (sint.nat base) x).length < 2^63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p old }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"SetString"))
        (Val #(radixText (sint.nat base) x))) (Val #base))
    {{ RET (PairV #p #true); ownInt p x }} := by
  have call := wp_SetString (GF := GF) (hG := hG) p old _ base (.inr ⟨lo,hi⟩) len
    (ordinary.explicit (by word) _)
  simp only [parseInt_radixText _ _ (by word : 2 ≤ sint.nat base) (by word : sint.nat base ≤ 62),
    Option.isSome_some,↓reduceIte,parseState] at call
  exact call

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx package_sem in
/-- Signed output in the domain of Text always fits the input length of SetString. -/
theorem math.big.textDomain.signed_length {x : _root_.Int} {base : w64}
    (h : textDomain x.natAbs base) : (radixText (sint.nat base) x).length < 2^63 := by
  have lo : 2 ≤ sint.nat base := by
    rcases h with ⟨packed,_⟩ | ⟨valid,-⟩
    · have := packed.bounds; word
    · word
  have fit := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := x.natAbs))
    (Nat.pow_le_pow_left lo _)
  have len := (radixMagnitude_fit _ _ _ lo fit (by omega)).1
  have bits : x.natAbs.log2 + 1 ≤ 2^53 := by
    rcases h with ⟨_,h⟩ | ⟨_,h | ⟨_,h⟩⟩
    · exact h
    · by_cases z : x.natAbs = 0
      · rw [z]; decide
      have := (Nat.log2_lt z).mpr h
      omega
    · omega
  rw [radixText,List.length_append]
  split
  · change 1 + _ < _
    omega
  · change 0 + _ < _
    omega

/-- SetString accepts the signed digits returned by Text in every supported scanning base. -/
theorem math.big.Int.wp_SetString_text (p : Loc) (old x : _root_.Int) (base : w64)
    (domain : textDomain x.natAbs base) (ordinary : ordinaryRadix (sint.nat base)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p old }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"SetString"))
        (Val #(radixText (sint.nat base) x))) (Val #base))
    {{ RET (PairV #p #true); ownInt p x }} :=
  wp_SetString_encoded p old x base domain.bounds.1 domain.bounds.2 ordinary domain.signed_length

/-- Recover a non-nil receiver's MarshalText payload and preserve its bytes. -/
theorem math.big.Int.wp_UnmarshalText_encoded (p : Loc) (old x : _root_.Int)
    (s : GoSlice) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p old ∗ s ↦*{dq} radixText 10 x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"UnmarshalText")) (Val #s))
    {{ RET #interface.nil; ownInt p x ∗ s ↦*{dq} radixText 10 x }} := by
  obtain ⟨parsed, base, _⟩ := decimal_roundtrip x
  have allowed : ordinaryRadix (parseNumber 0 (radixText 10 x)).base := by
    rw [base]; unfold ordinaryRadix; decide
  iintro %Φ ⟨#Hpkg, Hp, Hs⟩ HΦ
  wp_apply wp_UnmarshalText p old s _ dq allowed $$ [$Hp $Hs] as %err ⟨Hp, Hs, %ok⟩
  simp only [parsed, parseState, Option.isSome_some, iff_true] at *
  subst err
  iapply HΦ; iframe

/-- Recover a non-nil receiver's MarshalJSON payload and preserve its bytes. -/
theorem math.big.Int.wp_UnmarshalJSON_encoded (p : Loc) (old x : _root_.Int)
    (s : GoSlice) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p old ∗ s ↦*{dq} radixText 10 x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"UnmarshalJSON")) (Val #s))
    {{ RET #interface.nil; ownInt p x ∗ s ↦*{dq} radixText 10 x }} := by
  obtain ⟨parsed, base, ne⟩ := decimal_roundtrip x
  have allowed : ordinaryRadix (parseNumber 0 (radixText 10 x)).base := by
    rw [base]; unfold ordinaryRadix; decide
  iintro %Φ ⟨#Hpkg, Hp, Hs⟩ HΦ
  wp_apply wp_UnmarshalJSON p old s _ dq allowed $$ [$Hp $Hs] as %err ⟨Hp, Hs, %ok⟩
  simp only [ite_eq_right ne, parsed, parseState, Option.isSome_some, iff_true] at *
  subst err
  iapply HΦ; iframe

/-- ProbablyPrime decides primality exactly through 10002. The upper bound on
reps prevents signed overflow when Go adds the final base-two round. -/
theorem math.big.Int.wp_ProbablyPrime_small (p : Loc) (n : _root_.Int) (reps : w64)
    (lo : 0 ≤ sint.Z reps) (hi : sint.Z reps < 2^63-1) (limit : n ≤ 10002) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p n }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"ProbablyPrime")) (Val #reps))
    {{ (b : Bool), RET #b; ownInt p n ∗ ⌜b = true ↔ n = 2 ∨ OddPrime n⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp⟩ HΦ
  wp_apply wp_ProbablyPrime p n reps lo (probableSafe.small limit)
    $$ [$Hp] as %b ⟨Hp, %h⟩
  iapply HΦ
  iframe
  ipureintro
  exact h.exact_small limit (by word)

namespace math.big

/- Arithmetic requires a writable receiver. Use wp_left, wp_right, wp_into,
wp_same_input or wp_self to discharge aliasing conditions at a call site. -/
theorem Int.wp_Add_frac : Int.Add.fracSpec (GF := GF) (hG := hG) := fun p q r z x y d e => by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  ihave H := arithmetic_frac p q r z x y d e $$ H
  wp_apply wp_add_framed nat.wp_cmp nat.wp_add nat.wp_sub p q r x y (fracKept p q r x y d e)
    $$ [$H] as H
  iapply HΦ; iexact H

theorem Int.wp_Sub_frac : Int.Sub.fracSpec (GF := GF) (hG := hG) := fun p q r z x y d e => by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  ihave H := arithmetic_frac p q r z x y d e $$ H
  wp_apply wp_sub_framed nat.wp_cmp nat.wp_add nat.wp_sub p q r x y (fracKept p q r x y d e)
    $$ [$H] as H
  iapply HΦ; iexact H

theorem Int.wp_Mul_frac : Int.Mul.fracSpec (GF := GF) (hG := hG) := fun p q r z x y d e => by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  icases pack_frac p q r z x y d e $$ H with ⟨%f, %g, %h, H, Hclose⟩
  wp_apply wp_publicMulAt p q r x y f g (wp_signedMulAt null (W64 0) p q r x y f g h.1 h.2
    (fun _ s a b ws xs ys dx dy ax ay _ _ _ _ => nat.wp_mul null (W64 0) s a b ws xs ys dx dy ax ay)
    (fun _ s a ws xs dx ax _ _ => nat.wp_sqr null (W64 0) s a ws xs dx ax))
    $$ [$H] as ⟨Hp, Hk⟩
  iapply HΦ; iframe Hp; iapply Hclose $$ Hk

theorem Int.wp_Set_frac (d : DFrac) : Int.Set.fracSpec (GF := GF) (hG := hG) d :=
  Int.Set.wp_frac d nat.wp_set

theorem Int.wp_Abs_frac (d : DFrac) : Int.Abs.fracSpec (GF := GF) (hG := hG) d :=
  Int.Abs.wp_frac d (Int.wp_Set_frac d)

theorem Int.wp_Neg_frac (d : DFrac) : Int.Neg.fracSpec (GF := GF) (hG := hG) d :=
  Int.Neg.wp_frac d (Int.wp_Set_frac d)

theorem Int.wp_Quo_frac : Int.Quo.fracSpec (GF := GF) (hG := hG) :=
  fun p q r z x y d e h =>
    wp_quotientSharesFor (magnitudeDiv.unrestricted nat.wp_div) p q r z x y d e h trivial

theorem Int.wp_Rem_frac : Int.Rem.fracSpec (GF := GF) (hG := hG) :=
  fun p q r z x y d e h =>
    wp_remainderSharesFor (magnitudeDiv.unrestricted nat.wp_div) p q r z x y d e h trivial

theorem Int.wp_QuoRem_frac : Int.QuoRem.fracSpec (GF := GF) (hG := hG) :=
  wp_pair_shares nat.wp_div

theorem Int.wp_Div_frac : Int.Div.fracSpec (GF := GF) (hG := hG) :=
  wp_euclideanDivShares Int.wp_QuoRem_frac nat.wp_cmp nat.wp_add nat.wp_sub

theorem Int.wp_Mod_frac : Int.Mod.fracSpec (GF := GF) (hG := hG) :=
  wp_euclideanModShares Int.wp_QuoRem_frac wp_alias Int.wp_Set_frac Int.wp_Add_frac Int.wp_Sub_frac

theorem Int.wp_DivMod_frac : Int.DivMod.fracSpec (GF := GF) (hG := hG) :=
  wp_euclideanPairShares Int.wp_QuoRem_frac wp_alias Int.wp_Set_frac Int.wp_Add_frac Int.wp_Sub_frac
    nat.wp_cmp nat.wp_add nat.wp_sub

theorem Int.wp_Mod_left (p r : Loc) (x y : Int) (hy : y ≠ 0) (e : DFrac := .own 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ ownInt r y e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mod")) (Val #p)) (Val #r))
    {{ RET #p; ownInt p (x % y) ∗ ownInt r y e }} :=
  wp_div_left Int.wp_Mod_frac p r x y e hy

theorem Int.wp_Quo_into (p q r : Loc) (z x y : Int) (hy : y ≠ 0)
    (d : DFrac := .own 1) (e : DFrac := .own 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x d ∗ ownInt r y e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Quo")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x.tdiv y) ∗ ownInt q x d ∗ ownInt r y e }} :=
  wp_div_into Int.wp_Quo_frac p q r z x y d e hy

theorem Int.wp_lehmerGCD_frac (da db : DFrac) :
    Int.lehmerGCD.fracSpec (GF := GF) (hG := hG) da db :=
  wp_lehmerSharesFor (P := fun _ => True) da db (by simp)
    (fun p q r z x y _ => wp_into Int.wp_Mul_frac p q r z x y da (.own 1))
    (fun p r x y h _ => wp_div_left Int.wp_Div_frac p r x y db h)
    Int.wp_Set (Int.wp_Abs_frac da) (Int.wp_Abs_frac db) Int.wp_SetInt64
    nat.wp_cmp nat.wp_add nat.wp_sub wp_mulW wp_lehmerSimulate wp_lehmerUpdate wp_euclidUpdate nat.wp_set

private theorem gcd_shares (da db : DFrac) :
    integerGcdFor (GF := GF) (hG := hG) (fun _ => True) da db :=
  wp_integerSharesFor da db (Int.wp_lehmerGCD_frac da db)
    (Int.wp_Set_frac da) (Int.wp_Set_frac db) Int.wp_SetUint64

theorem Int.wp_GCD_frac (da db : DFrac) : Int.GCD.fracSpec (GF := GF) (hG := hG) da db :=
  fun p x y l m z u v a b =>
    gcd_shares da db none p x y l m z u v a b (fun _ => rfl) (fun _ => rfl) trivial

theorem Int.wp_ModInverse_frac (dg dn : DFrac) :
    Int.ModInverse.fracSpec (GF := GF) (hG := hG) dg dn :=
  fun p l m z g n hn =>
    wp_inverseSharesFor (P := fun _ => True) dg dn
      (fun a b => gcd_shares (normalizedShare a dg) (normalizedShare b dn))
      Int.wp_Set nat.wp_cmp (Int.wp_Neg_frac dn)
      (fun b p q r x y h _ => wp_div_into Int.wp_Mod_frac p q r 0 x y dg (normalizedShare b dn) h)
      (fun b p q r z x y => wp_into Int.wp_Add_frac p q r z x y (.own 1) (normalizedShare b dn))
      none p l m z g n hn (fun _ => rfl) trivial

theorem Int.wp_Sign_frac (dq : DFrac) :
    Int.Sign.fracSpec (GF := GF) (hG := hG) dq :=
  Int.Sign.wp_frac dq

theorem Int.wp_IsInt64_frac (dq : DFrac) :
    Int.IsInt64.fracSpec (GF := GF) (hG := hG) dq :=
  Int.IsInt64.wp_frac dq math.big.wp_low64

theorem Int.wp_IsUint64_frac (dq : DFrac) :
    Int.IsUint64.fracSpec (GF := GF) (hG := hG) dq :=
  Int.IsUint64.wp_frac dq

theorem Int.wp_Int64_frac (dq : DFrac) :
    Int.Int64.fracSpec (GF := GF) (hG := hG) dq :=
  Int.Int64.wp_frac dq math.big.wp_low64

theorem Int.wp_Uint64_frac (dq : DFrac) :
    Int.Uint64.fracSpec (GF := GF) (hG := hG) dq :=
  Int.Uint64.wp_frac dq math.big.wp_low64

theorem Int.wp_BitLen_frac (dq : DFrac) :
    Int.BitLen.fracSpec (GF := GF) (hG := hG) dq :=
  Int.BitLen.wp_frac dq math.big.nat.wp_bitLen

theorem Int.wp_TrailingZeroBits_frac (dq : DFrac) :
    Int.TrailingZeroBits.fracSpec (GF := GF) (hG := hG) dq :=
  Int.TrailingZeroBits.wp_frac dq math.big.nat.wp_trailingZeroBits

theorem Int.wp_Bit_frac (dq : DFrac) :
    Int.Bit.fracSpec (GF := GF) (hG := hG) dq :=
  Int.Bit.wp_frac dq math.big.nat.wp_bit math.big.nat.wp_sub

theorem Int.wp_Bytes_frac (dq : DFrac) :
    Int.Bytes.fracSpec (GF := GF) (hG := hG) dq :=
  Int.Bytes.wp_frac dq math.big.nat.wp_bytes

theorem Int.wp_FillBytes_frac (dq : DFrac) :
    Int.FillBytes.fracSpec (GF := GF) (hG := hG) dq :=
  Int.FillBytes.wp_frac dq math.big.nat.wp_bytes

theorem Int.wp_Cmp_frac (dq dr : DFrac) :
    Int.Cmp.fracSpec (GF := GF) (hG := hG) dq dr :=
  Int.Cmp.wp_frac dq dr math.big.nat.wp_cmp

theorem Int.wp_CmpAbs_frac (dq dr : DFrac) :
    Int.CmpAbs.fracSpec (GF := GF) (hG := hG) dq dr :=
  Int.CmpAbs.wp_frac dq dr math.big.nat.wp_cmp

end math.big

end results

end Perennial
