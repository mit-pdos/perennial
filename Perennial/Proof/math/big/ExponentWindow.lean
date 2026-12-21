/- Reading a big-endian stream of four-bit windows from little-endian words. -/
module

public import Perennial.Proof.math.big.MontgomeryInverse
public import Perennial.Proof.math.big.Binary
public import Perennial.Spec.math.big.nat__montgomery

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def windowDigit (v : w64) := (v >>> W64 60).toNat

theorem digit_lt (v : w64) : windowDigit v < 16 := by
  unfold windowDigit
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (W64 60).toNat = 60 by rfl]
  have := v.isLt
  omega

structure ExpWindow (hi : Nat) (w j v : w64) (e : Nat) : Prop where
  bound : j.toNat ≤ 64
  multiple : j.toNat % 4 = 0
  value : e * 2^64 + v.toNat = (hi * 2^64 + w.toNat) * 2^j.toNat

namespace ExpWindow

variable {hi e : Nat} {w j v : w64}

theorem start (hi : Nat) (w : w64) : ExpWindow hi w (W64 0) w hi :=
  ⟨by decide, by decide, by rw [show (W64 0).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one]⟩

theorem step (s : ExpWindow hi w j v e) (h : j.toNat < 64) :
    ExpWindow hi w (j + W64 4) (v <<< W64 4) (e*16 + windowDigit v) := by
  have hj : (j+W64 4).toNat = j.toNat + 4 := by word
  have := s.multiple
  constructor
  · omega
  · omega
  rw [hj, Nat.pow_add, ← Nat.mul_assoc, ← s.value]
  unfold windowDigit
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (W64 60).toNat = 60 by rfl]
  have hv : (v <<< W64 4).toNat = (v.toNat * 16) % 2^64 := by
    change (v <<< (4 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hv]
  omega

theorem first (s : ExpWindow hi w j v e) (hh : hi = 0) (hj : j = W64 0) : e = 0 := by
  have := s.value
  rw [hh, hj, show (W64 0).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one] at this
  have := w.isLt
  omega

theorem finish (s : ExpWindow hi w j v e) (h : 64 ≤ j.toNat) :
    e = hi * 2^64 + w.toNat := by
  have := s.bound
  have he := s.value
  rw [show j.toNat = 64 by omega] at he
  have := v.isLt
  omega

end ExpWindow

theorem exponent_cons (w : w64) (ws : List w64) :
    (natValue (w :: ws)).toNat = (natValue ws).toNat * 2^64 + w.toNat := by
  have := natValue_nonneg ws
  rw [natValue]
  unfold uint.Z
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_montSquare (mont : nat.montgomery.spec (GF := GF) (hG := hG))
    (s x m : GoSlice) (ws xs ms : List w64) (dm : DFrac) (k : w64)
    (ex : x.len = m.len) (hn : 0 < sint.Z m.len) (hm : 0 < natValue ms)
    (hk : (2 : Int)^64 ∣ natValue ms * uint.Z k + 1)
    (a : Int) (e : Nat) (rep : MontRep (natValue ms) (sint.nat m.len) (a^e) (natValue xs)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦* xs ∗ m ↦*{dm} ms }}
      (App (App (App (App (App (Val (s @!! nat.ty @!! go!"montgomery"))
        (Val #x)) (Val #x)) (Val #m)) (Val #k)) (Val #m.len))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        x ↦* xs ∗ m ↦*{dm} ms ∗
        ⌜r.len = m.len ∧ MontRep (natValue ms) (sint.nat m.len) (a^(e*2)) (natValue rs)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hs, Hc, Hx, Hm⟩ HΦ
  icases (half_words _ _).1 $$ Hx with ⟨Hx, Hy⟩
  wp_apply mont s x x m ws xs xs ms _ _ dm k m.len ex ex rfl hn hm hk
    $$ [$Hs $Hc $Hx $Hy $Hm] as %r ⟨%rs, Hr, Hrc, -, Hx, Hy, Hm, %lr, %h, -⟩
  ihave Hx := (half_words _ _).2 $$ [$Hx $Hy]
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  rw [Nat.mul_two, Int.pow_add]
  exact ⟨lr, MontRep.mul hk rep rep h⟩

end Perennial.math.big
