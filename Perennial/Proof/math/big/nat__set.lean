/-
The proof of `math/big.nat.set`.
-/
module

public import Perennial.Spec.math.big.nat__set
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.WordBounds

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

theorem math.big.nat.set.wp_proof
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG)) :
    math.big.nat.set.spec (GF := GF) (hG := hG) := fun s ws x xs d ha recv hp hc => by
  have wp_make := math.big.wp_make_owned wp_make
  wp_start as ⟨Hs, Hc, Hx⟩
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    ihave %hx := ownSlice_wf $$ Hs
    ihave %hl := ownSlice_len $$ Hs
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_make x xs x.len hx.1 (.inl hx.2) recv hp hc $$ [$Hs $Hc] as %r ⟨%vs, Hr, Hrc, -, -, %hr⟩
    obtain ⟨rfl, hv⟩ := hr.2 hx.2
    rw [← slice_slice_trivial (V := w64)]
    ihave %hlen := ownSlice_len $$ Hr
    rw [hl.1, ← hlen.1, List.take_length, hlen.1, ← hl.1, List.take_length] at hv
    subst vs
    wp_apply wp_copy_self x xs $$ Hr as %n Hr
    iapply HΦ
    iframe
    unfold backing; ileft; ipureintro; exact slice_slice_trivial _
  | some dq =>
    simp only [operand]
    ihave %hx := ownSlice_len $$ Hx
    ihave %hb := words_bound x dq xs $$ Hx
    unfold maxAddr at hb
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_make s ws x.len hx.2 (.inr (by omega)) recv hp hc $$ [$Hs $Hc] as %r ⟨%vs, Hr, Hrc, Hold, Holdc, %hr⟩
    ihave %hv := ownSlice_len $$ Hr
    wp_apply wp_slice_copy r vs x xs dq $$ [$Hr $Hx] as %n ⟨-, Hr, Hx⟩
    have hl : vs.length = xs.length := by rw [hv.1, hr.1, hx.1]
    simp only [hl, List.take_length, List.drop_of_length_le (Nat.le_of_eq hl), List.append_nil]
    ihave Hback := backing.make s r ws x.len (by
      intro h
      rw [hr.1]; exact (hr.2 h).1) $$ [$Hold $Holdc]
    iapply HΦ
    iframe

end proof

end Perennial
