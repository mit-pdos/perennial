/-
The proof of `math/big.lshVU_g`.
-/
module

public import Perennial.Spec.math.big.lshVU_g

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.lshVU_g.wp_proof :
    math.big.lshVU_g.spec (GF := GF) (hG := hG) := fun z x a zs xs extra dq s hx hl hp hs ha => by
  wp_start as ⟨Hz, Ha⟩
  ihave %hz := ownSlice_len $$ Hz
  wp_auto
  rw [decide_eq_true hx]
  wp_auto

  have hn : 0 < sint.Z z.len := by rw [hl, hz.1] at hp; word
  rw [decide_eq_false (show s ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show z.len ≠ W64 0 by word)]
  wp_auto
  let t := W64 64 - s
  rw [shift_mask s hs.2, shift_mask t (by unfold t; word)]
  have hst : s.toNat + t.toNat = 64 := by unfold t; word
  rw [ite_eq_left (by word)]
  let m := sint.nat (z.len - W64 1)
  have hm : m + 1 = xs.length := by unfold m; rw [hl, hz.1]; word
  have hm' : m < xs.length := by omega
  wp_apply wp_read_shift _ z x a zs xs extra zs dq (sint.Z (z.len - W64 1)) xs[m] (by word)
    (List.getElem?_eq_getElem hm') ha (fun _ _ => rfl) $$ [$Hz $Ha] as ⟨Hz, Ha⟩
  let c := xs[m] >>> t
  -- The shifted suffix includes the carry from the next unprocessed word.
  ihave HI : (∃ (j : w64) (rs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "Hz" ∷ z ↦* rs ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len ∧ rs.length = zs.length ∧
        (let k := sint.nat j
         (∀ n, n ≤ k → rs[n]? = zs[n]?) ∧
         natValue (rs.drop (k+1)) + radix (m-k) * uint.Z c =
           2 ^ s.toNat * natValue (xs.drop (k+1)) + uint.Z (xs[k]?.getD (W64 0) >>> t))⌝ :
      IProp GF) $$ [i Hz]
  · iexists z.len - W64 1, zs
    iframe
    ipureintro
    refine ⟨by word, by word, rfl, fun _ _ => rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega),
      List.getElem?_eq_getElem hm']
    change natValue [] + radix (m-m) * uint.Z c = 2 ^ s.toNat * natValue [] + uint.Z c
    simp [radix, natValue]
  wp_for HI
  wp_if_destruct
  · obtain ⟨hj, hj', lr, ht, he⟩ := Hj
    let k := sint.nat j
    have hk : k < xs.length := by unfold k; rw [hl, hz.1]; word
    have hk' : 0 < k := by unfold k; word
    have hp' : sint.nat (j - W64 1) + 1 = k := by unfold k; word
    let i := sint.nat (j - W64 1)
    have hi : i < xs.length := by omega
    have h0 : xs[k]? = some xs[k] := List.getElem?_eq_getElem hk
    have h1 : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
    rw [ite_eq_left (by word)]
    wp_apply wp_read_shift _ z x a zs xs extra rs dq (sint.Z j) _ hj h0 ha ht
      $$ [$Hz $Ha] as ⟨Hz, Ha⟩
    rw [ite_eq_left (by word)]
    wp_apply wp_read_shift _ z x a zs xs extra rs dq (sint.Z (j - W64 1)) _ (by word)
      h1 ha (fun n hn => ht n (by change n ≤ i at hn; omega)) $$ [$Hz $Ha] as ⟨Hz, Ha⟩
    let w := (xs[k] <<< s) ||| (xs[i] >>> t)
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index z (sint.Z j) rs w $$ [Hz] as Hz
    · iframe; ipureintro; rw [lr, hz.1]; unfold sint.nat; rw [Int.toNat_of_nonneg hz.2]; word
    wp_for_post
    iframe
    iexists j - W64 1, rs.set k w
    iframe
    ipureintro
    refine ⟨by word, by word, by simp [lr], ?_⟩
    constructor
    · intro n hn
      rw [List.getElem?_set_ne (by omega)]
      exact ht n (by omega)
    rw [hp', h1, List.drop_eq_getElem_cons (by simp; omega), List.getElem_set_self _,
      List.drop_set_of_lt (by omega), List.drop_eq_getElem_cons hk,
      natValue, natValue, show m - i = m - k + 1 by omega, radix_succ]
    rw [h0] at he
    have := shift_left_step xs[k] xs[i] s t hst
    simp only [w, Option.getD_some] at he ⊢
    grind
  · obtain ⟨hj, hj', lr, ht, he⟩ := Hj
    have hj0 : sint.nat j = 0 := by word
    rw [hj0] at ht he
    have h0 : xs[0]? = some xs[0] := List.getElem?_eq_getElem hp
    rw [ite_eq_left (by word)]
    wp_apply wp_read_shift _ z x a zs xs extra rs dq (sint.Z (W64 0)) _ (by decide) h0 ha ht
      $$ [$Hz $Ha] as ⟨Hz, Ha⟩
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index z (sint.Z (W64 0)) rs (xs[0] <<< s) $$ [Hz] as Hz
    · iframe; ipureintro; rw [lr, hz.1]; unfold sint.nat; rw [Int.toNat_of_nonneg hz.2]; word
    iapply HΦ
    iexists rs.set 0 (xs[0] <<< s)
    iframe
    ipureintro
    rw [h0, Nat.sub_zero] at he
    simp only [Option.getD_some] at he
    have hw := shift_left_step xs[0] (W64 0) s t hst
    rw [show W64 0 >>> t = W64 0 by simp, show xs[0] <<< s ||| W64 0 = xs[0] <<< s by simp, show uint.Z (W64 0) = 0 from rfl] at hw
    have hrs : rs.set 0 (xs[0] <<< s) = (xs[0] <<< s) :: rs.drop 1 := by
      rw [← List.drop_zero (l := rs.set 0 (xs[0] <<< s)), List.drop_eq_getElem_cons (by simp; omega),
        List.getElem_set_self _, List.drop_set_of_lt (by omega)]
    have hxs : xs = xs[0] :: xs.drop 1 := by simpa using List.drop_eq_getElem_cons hp
    have hv : natValue xs = uint.Z xs[0] + 2 ^ 64 * natValue (xs.drop 1) := by
      exact congrArg natValue hxs
    rw [hrs, natValue, ← hl, ← hm, radix_succ]
    grind

end proof

end Perennial
