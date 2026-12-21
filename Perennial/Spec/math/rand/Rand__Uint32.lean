/-
`math/rand.Rand.Uint32`'s spec.
-/
module

public import Perennial.Proof.math.rand.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.rand.Assumptions]

/-- `r.Uint32()`, preserves the state predicate of the local generator. -/
abbrev math.rand.Rand.Uint32.spec : Prop :=
  ∀ (r : Loc),
    {{ ownLocalRand (GF := GF) (hG := hG) r }}
      (App (Val (r @!! go.GoType.PointerType Rand.ty @!! go!"Uint32")) (Val #()))
    {{ (x : w32), RET #x; ownLocalRand r }}

end spec

end Perennial
