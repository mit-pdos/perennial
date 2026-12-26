/-
The proof of `runtime.GOMAXPROCS`.
-/
module

public import Perennial.Spec.runtime.GOMAXPROCS
public import Perennial.Spec.runtime.processors

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : runtime.Assumptions]

theorem runtime.GOMAXPROCS.wp_proof
    (wp_processors : runtime.processors.spec (GF := GF) (hG := hG)) :
    runtime.GOMAXPROCS.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start as %Hn
  -- for a positive `n` under the premise, `int32(n)` is `n`: neither negative nor above
  -- `math.MaxInt32 - 31`
  have hc : sint.Z n ≤ 0 ∨ (W32 (sint.Z n)).toInt = sint.Z n := by
    by_cases h : sint.Z n ≤ 0
    · exact .inl h
    · right
      have h' : 0 < sint.Z n := by omega
      show (BitVec.ofInt 32 _).toInt = _
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [sint.Z] at * <;> omega
  have h0 : (W32 0).toInt = 0 := rfl
  have h1 : (W64 0).toInt = 0 := rfl
  have h2 : (W32 2147483616).toInt = 2147483616 := rfl
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | (exfalso; simp only [sint.Z] at *; rcases hc with hc | hc <;> omega)
    | (wp_apply wp_processors as %k -
       iapply HΦ
       itrivial)

end proof

end Perennial
