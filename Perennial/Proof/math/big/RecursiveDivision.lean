/-
The recursive division entry point clears the quotient before the first step.
-/
module

public import Perennial.Proof.math.big.DivisionRoom
public import Perennial.Proof.math.big.BitUpdate
public import Perennial.Spec.math.big.nat__divBasic
public import Perennial.Spec.math.big.nat__norm

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A recursive call may allocate after either writable buffer has changed. -/
def divisionFrame (s : GoSlice) (F : IProp GF) (q u v : GoSlice) (vs : List w64) (dq : DFrac) : Prop :=
  ∀ qs us : List w64, covers s (iprop(F ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs))

variable [package_sem : math.big.Assumptions]

abbrev recursiveDivision : Prop :=
  ∀ (p : Loc) (s : GoSlice) (F : IProp GF) (q u v : GoSlice) (qs us vs : List w64) (dq : DFrac),
    scaledDivisor vs → v.cap = v.len →
    divisionRoom vs.length qs.length (natValue us) →
    divisionFrame s F q u v vs dq →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        stackTop p s ∗ F ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs }}
      (App (App (App (Val (q @!! nat.ty @!! go!"divRecursive")) (Val #p)) (Val #u)) (Val #v))
    {{ RET #(); ∃ (out rem : List w64),
        stackAfter p s ∗ F ∗ q ↦* out ∗ u ↦* rem ∗ v ↦*{dq} vs ∗
        ⌜natValue us = natValue out * natValue vs + natValue rem ∧ natValue rem < natValue vs⌝ }}

abbrev divisionStep (N : Nat) : Prop :=
  ∀ (p : Loc) (s : GoSlice) (F : IProp GF) (q u v : GoSlice) (qs us vs : List w64) (dq : DFrac) (depth : w64),
    vs.length ≤ N → scaledDivisor vs → v.cap = v.len → natValue qs = 0 →
    divisionRoom vs.length qs.length (natValue us) →
    divisionFrame s F q u v vs dq →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        stackTop p s ∗ F ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs }}
      (App (App (App (App (Val (q @!! nat.ty @!! go!"divRecursiveStep")) (Val #p)) (Val #u))
        (Val #v)) (Val #depth))
    {{ RET #(); ∃ (out rem : List w64),
        stackAfter p s ∗ F ∗ q ↦* out ∗ u ↦* rem ∗ v ↦*{dq} vs ∗
        ⌜natValue us = natValue out * natValue vs + natValue rem ∧ natValue rem < natValue vs⌝ }}

theorem wp_divRecursive (step : ∀ N, divisionStep (GF := GF) (hG := hG) N) :
    recursiveDivision (GF := GF) (hG := hG) := fun p s F q u v qs us vs dq hv hcap hfit hc => by
  wp_start as ⟨Hp, HF, Hq, Hu, Hv⟩
  wp_auto
  wp_apply wp_slice_clear $$ Hq as Hq
  have hz : natValue (List.replicate qs.length (zero_val w64)) = 0 := natValue_pad [] _
  wp_method_call
  wp_auto
  wp_apply step vs.length p s F q u v _ us vs dq (W64 0) (by omega) hv hcap hz
    (by rw [List.length_replicate]; exact hfit) hc $$ [$Hp $HF $Hq $Hu $Hv] as H
  iapply HΦ
  iexact H

end Perennial.math.big
