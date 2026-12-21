/-
The inner loop adds qhat without normalizing after a decrement. Its
original length must fit even if the correction clears the high word.
-/
module

public import Perennial.Proof.math.big.DivisionScaling

@[expose] public section

namespace Perennial.math.big

/-- The dividend has one spare high bit in the combined width of the
divisor and quotient buffers. This bounds even an uncorrected estimate. -/
def divisionRoom (n w : Nat) (U : Int) : Prop := 2 * U < radix (n+w)

namespace divisionRoom

theorem scaled (xs : List w64) (n s : Nat) (hn : n ≤ xs.length) (hs : s < 64) :
    divisionRoom n (xs.length - n + 1) (natValue xs * 2^s) := by
  unfold divisionRoom
  rw [show n + (xs.length - n + 1) = xs.length + 1 by omega, radix_succ,
    Int.mul_left_comm, ← Int.pow_succ']
  have h : (2 : Int)^(s+1) ≤ 2^64 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s+1 ≤ 64)
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left h (natValue_nonneg xs))
    (Int.mul_lt_mul_of_pos_right (natValue_lt_radix xs) (by decide))

theorem fits {vs : List w64} {w : Nat} {U : Int}
    (h : divisionRoom vs.length w U) (hv : scaledDivisor vs) :
    U < radix w * natValue vs := by
  unfold divisionRoom at h
  rw [Nat.add_comm, radix_add] at h
  have he := Int.mul_le_mul_of_nonneg_left hv.lower (Int.le_of_lt (radix_pos w))
  rw [Int.mul_left_comm] at he
  omega

/-- Recursive calls reserve B+1 words for the quotient after dropping s
words from both arguments. The extra word supplies the spare bit. -/
theorem recursive (rs : List w64) (n B s : Nat) (hs : s ≤ n)
    (hu : natValue rs < radix (n+B)) :
    divisionRoom (n-s) (B+1) (natValue (rs.drop s)) := by
  have hb := (suffix_bounds rs 0 s).1
  rw [Nat.zero_add, List.drop_zero] at hb
  have hr : 2 * natValue rs < radix (n+B+1) := by
    rw [radix_succ]
    have := radix_pos (n+B)
    omega
  unfold divisionRoom
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (radix_pos s))
  rw [← radix_add, show s + (n-s + (B+1)) = n+B+1 by omega, Int.mul_left_comm]
  omega

theorem window {us vs qs rs : List w64} {j k : Nat}
    (h : divisionRoom vs.length qs.length (natValue us))
    (st : WideState us vs qs rs j) (hk : k ≤ qs.length) :
    divisionRoom vs.length (qs.length-k) (natValue (rs.drop k)) := by
  have hb := (suffix_bounds rs 0 k).1
  rw [Nat.zero_add, List.drop_zero] at hb
  have := st.value
  have := Int.mul_nonneg (natValue_nonneg qs) (natValue_nonneg vs)
  unfold divisionRoom at *
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (radix_pos k))
  rw [← radix_add, show k + (vs.length + (qs.length-k)) = vs.length+qs.length by omega,
    Int.mul_left_comm]
  omega

theorem estimate_length {n w B s : Nat} {U D L R : Int} {qs : List w64}
    (h : divisionRoom n w U) (e : WideEstimate n B s U D L (natValue qs) R)
    (hn : natNormalized qs) : qs.length ≤ w := by
  apply normalized_fits qs w hn
  have he := Int.mul_le_mul_of_nonneg_left e.high (natValue_nonneg qs)
  rw [Int.mul_left_comm] at he
  have := e.div
  have := e.rem
  unfold divisionRoom at h
  rw [Nat.add_comm, radix_add] at h
  exact Int.lt_of_mul_lt_mul_right (by omega) (Int.le_of_lt (radix_pos n))

end divisionRoom

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Accumulate one corrected wide digit at the bottom of the current window.
The estimate was normalized before correction, and subVW keeps its length. -/
theorem wp_add_window (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (z x : GoSlice) (us vs qs rs guess digit rem : List w64) (j : Nat) (k : w64) (dq : DFrac)
    {B s : Nat} {D L R : Int}
    (hv : scaledDivisor vs) (st : WideState us vs qs rs j)
    (room : divisionRoom vs.length qs.length (natValue us))
    (hk : 0 ≤ sint.Z k ∧ sint.nat k ≤ qs.length ∧ sint.nat k ≤ rs.length)
    (e : WideEstimate vs.length B s (natValue (rs.drop (sint.nat k))) D L (natValue guess) R)
    (hn : natNormalized guess) (hl : digit.length = guess.length)
    (he : natValue (rs.drop (sint.nat k)) = natValue digit * natValue vs + natValue rem)
    (hr : natValue rem < natValue vs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* qs ∗ x ↦*{dq} digit }}
      (App (App (Val (@! addTo)) (Val #(slice.slice z w64 k z.len))) (Val #x))
    {{ RET #(); ∃ out : List w64, z ↦* out ∗ x ↦*{dq} digit ∗
      ⌜WideState us vs out (rs.take (sint.nat k) ++ rem) (sint.nat k)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hx⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  have hlen := (room.window st hk.2.1).estimate_length e hn
  have hfit := st.accumulate_fits _ hk.2.2 _ _ (natValue_nonneg rem) he (room.fits hv)
  wp_apply wp_addTo_shifted wp_addTo z x qs digit k dq (by word) (.inr (by omega)) hfit
    $$ [$Hz $Hx] as ⟨%out, Hz, Hx, %ho⟩
  iapply HΦ
  iexists out
  iframe
  ipureintro
  exact st.advance _ hk.2.2 _ rem out he hr ho

end Perennial.math.big
