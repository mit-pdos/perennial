/-
The proof of `math/big.byteReader.ReadByte`.
-/
module

public import Perennial.Spec.math.big.byteReader__ReadByte

public import Perennial.Spec.fmt.Errorf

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

theorem math.big.byteReader.ReadByte.wp_proof
    (errorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    math.big.byteReader.ReadByte.spec (GF := GF) (hG := hG) := fun r P Q call => by
  wp_start as HP
  wp_auto
  wp_method_call
  wp_auto
  wp_apply call $$ [$HP] as %ch %size %err HQ
  by_cases one : size = W64 1
  · rw [decide_eq_true one]; wp_auto
    iapply HΦ; iexists ch,size,err; iframe
    ipureintro; simp [one]
  rw [decide_eq_false one]
  cases err with
  | ok e =>
    wp_auto
    iapply HΦ; iexists ch,size,(GoInterface.ok e); iframe
    ipureintro; simp
  | nil =>
    wp_auto
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.rune #ch]
    isplitr; · ipureintro; rfl
    iintro %sl ⟨Hsl,-⟩
    wp_apply errorf _ _ _ _ $$ [Hsl] as %err ⟨-,-⟩
    · iframe
      iapply fmt.argsOk_of_argsWf
      exact fmt.ArgsWf.cons_int _ _ _ (.int32 _) fmt.ArgsWf.nil
    iapply HΦ; iexists ch,size,interface.nil; iframe
    ipureintro; simp; exact one

end proof

end Perennial
