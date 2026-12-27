/-
`internal.fmtsort.compare`'s spec.
-/
module

public import Perennial.Proof.internal.fmtsort.Order

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

/-- `compare` orders (`comparesKeys`), at any type `T` whose layout no model changes:
* of underlying type `string`: Go's order on strings, bytewise;
* of underlying type `bool`: false before true;
* of a signed (2..6) or an unsigned (7..12) integer kind: the order of the values converted to
  `int64` or `uint64`.
Not stated for the other kinds of keys: floating-point numbers, pointers, channels, structs, arrays
and interfaces (the model is stuck on complex numbers). -/
abbrev internal.fmtsort.compare.spec : Prop :=
  (∀ {T : go.GoType} [T ↓u go.string] [go.NotLayoutModelled T],
    internal.fmtsort.comparesKeys GF T go.GoStringLt) ∧
  (∀ {T : go.GoType} [T ↓u go.bool] [go.NotLayoutModelled T],
    internal.fmtsort.comparesKeys GF T (fun x y : Bool => x = false ∧ y = true)) ∧
  (∀ {K : Type} [ZeroVal K] [TypedPointsto (GF := GF) K] {T u : go.GoType} [T ↓u u]
    [go.NotLayoutModelled T] [IntoValTyped (GF := GF) K T] (k : Nat) (f : K → w64)
    [∀ x : K, go.IsGoStepPureDet (Convert T go.int64) #x (Val #(f x))],
  go.kindOf u = some k → 2 ≤ k → k ≤ 6 →
    internal.fmtsort.comparesKeys GF T (fun x y : K => sint.Z (f x) < sint.Z (f y))) ∧
  (∀ {K : Type} [ZeroVal K] [TypedPointsto (GF := GF) K] {T u : go.GoType} [T ↓u u]
    [go.NotLayoutModelled T] [IntoValTyped (GF := GF) K T] (k : Nat) (f : K → w64)
    [∀ x : K, go.IsGoStepPureDet (Convert T go.uint64) #x (Val #(f x))],
  go.kindOf u = some k → 7 ≤ k → k ≤ 12 →
    internal.fmtsort.comparesKeys GF T (fun x y : K => uint.Z (f x) < uint.Z (f y)))

end spec

end Perennial
