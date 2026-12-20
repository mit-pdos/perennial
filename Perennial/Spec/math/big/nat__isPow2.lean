/-
`math/big.nat.isPow2`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Test whether a positive magnitude equals its lowest set bit. On success
return the exact exponent, on failure return zero. -/
abbrev math.big.nat.isPow2.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac), natNormalized ws → ws ≠ [] →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ s ↦*{dq} ws }}
      (App (Val (s @!! nat.ty @!! go!"isPow2")) (Val #()))
    {{ (r : w64) (ok : Bool), RET (PairV #r #ok); s ↦*{dq} ws ∗
        ⌜(ok = true ↔ natValue ws = 2^(natValue ws).trailingZeros) ∧
          (if ok then uint.Z r = ((natValue ws).trailingZeros : _root_.Int) else r = W64 0)⌝ }}

end spec

end Perennial
