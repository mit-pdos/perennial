/-
Arithmetic of the two loops in nat.setBytes.
-/
module

public import Perennial.Proof.math.big.Bytes
public import Perennial.Proof.math.big.Vector
public import Perennial.Proof.math.big.WordBounds

@[expose] public section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem decode_chunk (bs : List w8) (i : Nat) (hi : i ≤ bs.length) (hi' : 8 ≤ i) :
    byteValue (bs.take i) = 2 ^ 64 * byteValue (bs.take (i - 8)) +
      byteValue (subslice (i - 8) i bs) := by
  have h := byteValue_append ((bs.take i).take (i - 8)) ((bs.take i).drop (i - 8))
  rw [List.take_append_drop, List.take_take, Nat.min_eq_left (by omega),
    List.length_drop, List.length_take, Nat.min_eq_left hi, show i - (i - 8) = 8 by omega] at h
  exact h

theorem decode_byte (bs : List w8) (i : Nat) (hi : i < bs.length) :
    byteValue (bs.take (i + 1)) = 256 * byteValue (bs.take i) + uint.Z bs[i] := by
  rw [List.take_succ_eq_append_getElem hi, byteValue_snoc]

theorem insert_byte (d : w64) (b : w8) (s : w64) (hs : s.toNat ≤ 56)
    (hd : uint.Z d < 2 ^ s.toNat) :
    uint.Z (d ||| (W64 (uint.Z b) <<< s)) = uint.Z d + 2 ^ s.toNat * uint.Z b ∧
      uint.Z (d ||| (W64 (uint.Z b) <<< s)) < 2 ^ (s.toNat + 8) := by
  have hb : b.toNat < 256 := b.isLt
  have h1 : d.toNat < 2 ^ s.toNat := by
    change (d.toNat : Int) < 2 ^ s.toNat at hd
    exact_mod_cast hd
  have h2 : 2 ^ s.toNat * b.toNat + d.toNat < 2 ^ (s.toNat + 8) := by
    have := Nat.mul_le_mul_left (2 ^ s.toNat) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    rw [Nat.pow_add]; omega
  have h3 : 2 ^ (s.toNat + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have he : (d ||| (W64 (uint.Z b) <<< s)).toNat = 2 ^ s.toNat * b.toNat + d.toNat := by
    rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (W64 (uint.Z b)).toNat = b.toNat by word, Nat.mul_comm b.toNat,
      Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h1]
  unfold uint.Z
  rw [he, Nat.add_comm]
  constructor
  · push_cast; rfl
  · rw [Nat.add_comm]; exact_mod_cast h2

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem byte_buffer_bound (b : GoSlice) (bs : List w8) (dq : DFrac) :
    (b ↦*{dq} bs : IProp GF) ⊢ ⌜sint.Z b.len ≤ maxAddr⌝ := by
  iintro H
  ihave %hl := ownSlice_len $$ H
  by_cases h : bs = []
  · ipureintro; rw [h, List.length_nil] at hl; unfold maxAddr; word
  rw [ownSlice_unseal]
  unfold ownSliceDef
  icases H with (%he | ⟨H, -⟩)
  · exact absurd he.2 h
  icases typedPointsto_byte_array_bounds b.ptr _ (array.mk (sint.Z b.len) bs) dq h $$ H with %hb
  ipureintro
  omega

end

end Perennial.math.big
