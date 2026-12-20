/- Facts needed to split the conversion buffer at a power of the output base. -/
module

public import Perennial.Proof.math.big.FixedDigits
public import Perennial.Proof.math.big.Compare
public import Perennial.Proof.math.big.DivisionAlias
public import Perennial.Spec.math.big.nat__bitLen

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts]

theorem DivisorEntry.less {b i : Nat} {d : divisor} {ws : List w64}
    (entry : DivisorEntry b i d ws) {x : Int} (hx : 0 < x)
    (lt : sint.Z d.nbits' < (x.toNat.log2 : Int) + 1) : natValue ws < x := by
  have pos := natValue_pos ws entry.positive entry.normal
  rw [entry.bits] at lt
  have hi := (Nat.log2_lt (show (natValue ws).toNat ≠ 0 by omega)).mp
    (show (natValue ws).toNat.log2 < x.toNat.log2 by omega)
  have lo := Nat.log2_self_le (show x.toNat ≠ 0 by omega)
  omega

theorem DivisorEntry.room {b i : Nat} {d : divisor} {ws : List w64}
    (entry : DivisorEntry b i d ws) {k x : Nat} (lo : 2 ≤ b)
    (small : (natValue ws).toNat < x) (fit : x < b^k) : d.ndigits'.toNat < k := by
  rw [entry.power] at small
  by_cases lt : d.ndigits'.toNat < k
  · exact lt
  have := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_of_not_lt lt)
  omega

variable [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem conversionTable.take (t : GoSlice) (b : Nat) (ds : List divisor) (k : w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z t.len) :
    (conversionTable t b ds : IProp GF) ⊢
      conversionTable (slice.slice t divisor (W64 0) k) b (ds.take (sint.nat k)) := by
  unfold conversionTable
  iintro ⟨#Ht,#Hd⟩
  icases (ownSlice_split_all k t DFrac.discard ds hk).1 $$ Ht with ⟨H,-⟩
  iframe H; imodintro
  iintro %i %d %get
  iapply Hd $$ %i %d
  ipureintro
  rw [List.getElem?_take] at get
  split at get
  · exact get
  contradiction

theorem conversionTable.entry (t : GoSlice) (b : Nat) (ds : List divisor) (k : w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z t.len) :
    (conversionTable t b ds : IProp GF) ⊢
      ∃ (d : divisor) (ws : List w64), sliceIndexRef divisor (sint.Z k) t ↦□ d ∗
        d.bbb' ↦*□ ws ∗ ⌜DivisorEntry b k.toNat d ws⌝ := by
  unfold conversionTable
  iintro ⟨#Ht,#Hd⟩
  ihave %len := ownSlice_len $$ Ht
  have lt : k.toNat < ds.length := by word
  have get := List.getElem?_eq_getElem lt
  icases Hd $$ %k.toNat %ds[k.toNat] [] with ⟨%ws,Hw,-,%he⟩
  · ipureintro; exact get
  have get' : ds[(sint.Z k).toNat]? = some ds[k.toNat] := by rw [show (sint.Z k).toNat = k.toNat by word]; exact get
  icases ownSlice_elem_acc (sint.Z k) _ t _ ds hk.1 get' $$ Ht with ⟨H,-⟩
  iexists ds[k.toNat],ws
  iframe Hw; isplit; · iexact H
  ipureintro; exact he

theorem conversion_join (s : GoSlice) (h : w64) (b k x q r : Nat)
    (hl : 0 ≤ sint.Z h ∧ sint.Z h ≤ sint.Z s.len)
    (eq : x = q*b^k + r) (lt : r < b^k) :
    (slice.slice s w8 h s.len ↦* fixedDigits b k r : IProp GF) ⊢
      slice.slice s w8 (W64 0) h ↦* fixedDigits b h.toNat q -∗ s ↦* fixedDigits b (h.toNat+k) x := by
  rw [fixedDigits_division _ _ _ _ _ _ eq lt]
  iintro Hr Hl
  iapply (ownSlice_split_all h s (DFrac.own 1) _ hl).2
  rw [show sint.nat h = (fixedDigits b h.toNat q).length by rw [fixedDigits_length]; word,
    List.take_left,List.drop_left]
  iframe

end Perennial.math.big
