/-
`cmp.Compare`'s spec (at `string` and the integer types).
-/
module

public import Perennial.Proof.cmp.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : cmp.Assumptions]

/-- `Compare(x, y)` at the Go type `T`, whose `<` is `lt`: -1 if `x < y`, 0 if `x = y`, 1 if
`y < x`. -/
abbrev cmp.compareAt (GF : BundledGFunctors) {hlc : HasLC} [hG : HeapGS hlc GF]
    [GoSemanticsFunctions] (T : go.GoType) {V : Type} (lt : V → V → Prop) : Prop :=
  ∀ (x y : V),
    {{ (True : IProp GF) }}
      (App (App (Val #(functions Compare [T])) (Val #x)) (Val #y))
    {{ (r : w64), RET #r;
        ⌜(sint.Z r = -1 ∧ lt x y) ∨ (sint.Z r = 0 ∧ x = y) ∨ (sint.Z r = 1 ∧ lt y x)⌝ }}

/-- `Compare` at `string` (Go's order on strings, lexicographic on the bytes), at the signed and at
the unsigned integer types. (Not at the floating-point types, where a NaN is less than every other
value and equal to a NaN.) -/
abbrev cmp.Compare.spec : Prop :=
  cmp.compareAt GF (hG := hG) go.string go.GoStringLt ∧
  cmp.compareAt GF (hG := hG) go.int (fun x y : w64 => sint.Z x < sint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.int64 (fun x y : w64 => sint.Z x < sint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.int32 (fun x y : w32 => sint.Z x < sint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.int16 (fun x y : w16 => sint.Z x < sint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.int8 (fun x y : w8 => sint.Z x < sint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.uint (fun x y : w64 => uint.Z x < uint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.uint64 (fun x y : w64 => uint.Z x < uint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.uint32 (fun x y : w32 => uint.Z x < uint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.uint16 (fun x y : w16 => uint.Z x < uint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.uint8 (fun x y : w8 => uint.Z x < uint.Z y) ∧
  cmp.compareAt GF (hG := hG) go.uintptr (fun x y : w64 => uint.Z x < uint.Z y)

end spec

end Perennial
