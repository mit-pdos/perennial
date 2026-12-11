/-
`make` and `append` give non-nil slices (regression test).

`make([]T, len, cap)` is never `nil`, even at capacity `0` (`wp_slice_make3_nn`,
`wp_slice_make2_nn`), and `append` of a non-nil slice is not `nil` (`wp_slice_append_nn`). The
example is the shape of a byte-copy helper that must return a non-nil copy of an empty input
(`append(make([]byte, 0, 0), v...)`, as a protobuf `bytes` field that is present but empty).
-/
module

public import Perennial.Golang.Theory.Slice

@[expose] public section

namespace Perennial
namespace SliceNilTest

open Iris Iris.BI Iris.ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

/-- `make([]byte, 0, 0)` is not `nil`. -/
theorem make3_zero_nonnil (Φ : val → IProp GF) :
    (∀ sl : GoSlice, ⌜sl ≠ slice.nil⌝ -∗ Φ #sl) ⊢
      WP (App (App (Val #(functions go.make3 [go.SliceType go.byte])) (Val #(W64 0)))
        (Val #(W64 0))) {{ Φ }} := by
  iintro H
  wp_apply wp_slice_make3_nn (V := w8) (W64 0) (W64 0) ⟨by decide, by decide⟩
    as %sl ⟨-, -, %Hsl⟩
  iapply H $$ %sl %Hsl.2

/-- `append(make([]byte, 0, 0), v...)` is not `nil`, even for an empty `v`. -/
theorem copy_nonnil (v : GoSlice) (vs : List w8) (dq : DFrac) (Φ : val → IProp GF) :
    v ↦*{dq} vs ∗ (∀ sl : GoSlice, sl ↦* vs -∗ ⌜sl ≠ slice.nil⌝ -∗ Φ #sl) ⊢
      WP (App (App (Val #(functions go.append [go.SliceType go.byte]))
        (App (App (Val #(functions go.make3 [go.SliceType go.byte])) (Val #(W64 0)))
          (Val #(W64 0)))) (Val #v)) {{ Φ }} := by
  iintro ⟨Hv, H⟩
  wp_apply wp_slice_make3_nn (V := w8) (W64 0) (W64 0) ⟨by decide, by decide⟩
    as %sl ⟨Hsl, Hcap, %Hnn0⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hcap
  wp_apply wp_slice_append_nn (V := w8) sl [] v vs dq $$ [Hsl Hcap Hv]
    as %s' ⟨Hs', -, -, %Hnn⟩
  · iframe
  rw [List.nil_append]
  iapply H $$ %s' Hs' %(Hnn Hnn0.2)

/-- `make([]byte, n)` is not `nil`. -/
theorem make2_nonnil (n : w64) (hn : 0 ≤ sint.Z n) (Φ : val → IProp GF) :
    (∀ sl : GoSlice, ⌜sl ≠ slice.nil⌝ -∗ Φ #sl) ⊢
      WP (App (Val #(functions go.make2 [go.SliceType go.byte])) (Val #n)) {{ Φ }} := by
  iintro H
  wp_apply wp_slice_make2_nn (V := w8) n $$ [] as %sl ⟨-, -, %Hsl⟩
  · ipureintro; exact hn
  iapply H $$ %sl %Hsl

end

/--
info: 'Perennial.SliceNilTest.copy_nonnil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms copy_nonnil

end SliceNilTest
end Perennial
