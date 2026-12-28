/-
Shared definitions of the proofs of the Go `reflect` package: its `isPkgInit` (the tables
`kindNames` and `staticInts`).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Code.reflect
public import Perennial.GeneratedProof.reflect
public import Perennial.Proof.internal.gomodel.Base
public import Perennial.Proof.internal.reflectcore.Base
public import Perennial.Proof.iter.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.«unsafe».Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace reflect

/-- The table `kindNames` (`type.go`): the name of each `Kind`, by its number. -/
def kindNamesVal : List GoString :=
  [go!"invalid", go!"bool", go!"int", go!"int8", go!"int16", go!"int32", go!"int64", go!"uint",
   go!"uint8", go!"uint16", go!"uint32", go!"uint64", go!"uintptr", go!"float32", go!"float64",
   go!"complex64", go!"complex128", go!"array", go!"chan", go!"func", go!"interface", go!"map",
   go!"ptr", go!"slice", go!"string", go!"struct", go!"unsafe.Pointer"]

/-- The table `staticInts` (`structfield.go`): 0, 1, ..., 255. -/
def staticIntsVal : List w64 := (List.range 256).map fun i : Nat => W64 i

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- The package-initialized state (persistent: the package writes neither table after
initialization): `kindNames` holds `kindNamesVal`, which `Kind.String` reads, and `staticInts`
holds `staticIntsVal`, into which `Type.Field` points a field's `Index`. -/
abbrev isInit : IProp GF :=
  iprop((∃ sl : GoSlice, globalAddr kindNames ↦□ sl ∗ sl ↦*□ kindNamesVal) ∗
    ∃ sl : GoSlice, globalAddr staticInts ↦□ sl ∗ sl ↦*□ staticIntsVal)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.reflect :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.reflect :=
  build_get_is_pkg_init_wf

omit package_sem in
theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.reflect ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.reflect

end defs

/-- A kind is below 32 (it fits the kind bits of a flag). -/
theorem kindOf_lt {u : go.GoType} [GooseExts] [GoGlobalContext] [GoSemanticsFunctions] {k : Nat}
    (h : go.kindOf u = some k) : k < 27 := by
  unfold go.kindOf at h
  split at h <;> try (cases h; omega)
  simp only [List.find?] at h
  repeat (first | (split at h <;> try (cases h; omega)) | (simp at h; omega))
  all_goals simp_all

/-- `v` is an indirect `reflect.Value` of kind `k` (low 5 bits of `flag`) holding `any(q)` for
`q : *T`. -/
def Value.isIndirect [GooseExts] [GoGlobalContext] (v : Value) (k : w64) (T : go.GoType)
    (q : Loc) : Prop :=
  v.ptr' = interface.mkOk (go.PointerType T) #q ∧ v.flag' &&& W64 31 = k

/-! The shapes of types, `directIfaceN` and `zeroSizeN`, are in `Perennial.Proof.internal.reflectcore.Base`,
shared with `internal/reflectlite`. -/


section repr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `xv` is `ValueOf(any(x))` for a value `x : V` of a non-interface type `t` of kind `k`: for a
type whose values an interface stores in its data word (`directIfaceN n t = some true`), the
direct `Value` holding the interface; for another, the indirect `Value` holding `any(q)` for a
variable `q` holding `x` (as `internal.reflectlite.valueOfRepr`). -/
def valueOfRepr {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (xv : Value) (t : go.GoType)
    (k : Nat) (x : V) : IProp GF :=
  iprop(⌜(∃ n, reflect.directIfaceN n t = some true) ∧
      xv = Value.mk (go.tok t) (interface.mkOk t #x) (W64 k)⌝ ∨
    ∃ q : Loc, ⌜(∃ n, reflect.directIfaceN n t = some false) ∧
      xv = Value.mk (go.tok t) (interface.mkOk (go.PointerType t) #q) (W64 k ||| W64 128)⌝ ∗
      q ↦ x)

end repr

end reflect

end Perennial
