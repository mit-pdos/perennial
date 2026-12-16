/- A nil receiver or optional output owns no storage. -/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def optionalInt (p : Loc) (x : Int) : IProp GF :=
  if p = null then iprop(True) else ownInt p x

end Perennial.math.big
