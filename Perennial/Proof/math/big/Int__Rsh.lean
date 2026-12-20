/-
The proof of `math/big.Int.Rsh`.
-/
module

public import Perennial.Spec.math.big.Int__Rsh
public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.nat__add
public import Perennial.Proof.math.big.Unary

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

theorem math.big.Int.Rsh.wp_proof
    (wp_rsh : math.big.nat.rsh.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG)) :
    math.big.Int.Rsh.spec (GF := GF) (hG := hG) := fun p q z x u => by
  wp_start as ⟨Hq, Hp⟩
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  have no : natNormalized [W64 1] := by unfold natNormalized; decide
  have vo : natValue [W64 1] = 1 := rfl
  iunfold ownInt at Hq
  icases Hq with ⟨%b, %xs, Hq, Hxs, Hxc, %hx, %nx, %zx⟩
  wp_auto
  cases hb : b.neg'
  all_goals
    wp_auto
    icases open_unary p q z x b xs hx nx zx $$ [$Hq $Hxs $Hxc $Hp] with
      ⟨%a, %ws, %d, Hp, Hws, Hwc, Hx, %ax, Hkeep⟩
    wp_method_call
    wp_auto
  · wp_apply wp_rsh _ _ ws xs d u ax nx $$ [$Hws $Hwc $Hx]
      as %r ⟨%rs, Hr, Hrc, -, Hx, %hr⟩
    ihave Hkeep := Hkeep $$ Hx
    iapply HΦ
    iframe Hkeep
    unfold ownInt
    iexists _, rs
    iframe
    ipureintro
    simp [hb] at hx
    refine ⟨?_, hr.1, fun _ => rfl⟩
    rw [hx, Int.shiftRight_eq_div_pow]
    push_cast
    exact hr.2.symm
  have hpos := natValue_pos xs (fun h => by have := zx h; simp [hb] at this) nx
  ihave Ho : (operand (some DFrac.discard) one [W64 1] : IProp GF) $$ []
  · simp only [operand]; iexact Hwords
  wp_apply wp_sub _ _ one ws xs _ d (some DFrac.discard) ax (by simp [sameInput]) nx no
    (by omega) $$ [$Hws $Hwc $Hx $Ho] as %t ⟨%ts, Ht, Htc, -, Hx, -, %ht⟩
  ihave Hkeep := Hkeep $$ Hx
  wp_method_call
  wp_auto
  have h := wp_rsh t t ts ts none u (by simp [sameInput]) ht.1
  simp only [operand] at h
  wp_apply h $$ [Ht Htc] as %v ⟨%vs, Hv, Hvc, -, -, %hv⟩
  · iframe
  wp_method_call
  wp_auto
  have h := wp_add v v one vs vs _ none (some DFrac.discard) (by simp [sameInput])
    (by simp [sameInput]) hv.1 no v rfl rfl
  simp only [operand] at h
  wp_apply h $$ [Hv Hvc] as %r ⟨%rs, Hr, Hrc, -, -, -, %hr⟩
  · iframe Hv Hvc Hwords
  iapply HΦ
  iframe Hkeep
  unfold ownInt
  iexists _, rs
  iframe
  ipureintro
  simp [hb] at hx
  refine ⟨?_, hr.1, ?_⟩
  · let m := (natValue ts).toNat
    have := natValue_nonneg ts
    have hx' : x = Int.negSucc m := by unfold m; omega
    rw [hx', Int.negSucc_shiftRight]
    change Int.negSucc (m >>> u.toNat) = -natValue rs
    have he : ((m >>> u.toNat : Nat) : _root_.Int) = natValue vs := by
      rw [Int.natCast_shiftRight, Int.shiftRight_eq_div_pow, show (m : _root_.Int) = natValue ts by
        unfold m; omega]
      push_cast
      exact hv.2.symm
    omega
  intro he
  have : natValue rs = 0 := by rw [he]; rfl
  have := natValue_nonneg vs
  omega

end proof

end Perennial
