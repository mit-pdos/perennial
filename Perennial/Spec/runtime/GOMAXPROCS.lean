/-
`runtime.GOMAXPROCS`'s spec.
-/
module

public import Perennial.Proof.runtime.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : runtime.Assumptions]

/-- `runtime.GOMAXPROCS(n)`: some integer. `n` must be at most `math.MaxInt32 - 31` if it is
positive: gc sets the count to `int32(n)` and ends the process when that is negative ("procresize:
invalid arg") or above `math.MaxInt32 - 31` (`pMask.resize`'s `(nprocs+31)/32` overflows in
`int32`: "slice bounds out of range"). (Some larger `n`, such as `1 << 32`, are harmless; the
premise leaves them out.) -/
abbrev runtime.GOMAXPROCS.spec : Prop :=
  ∀ (n : w64),
  {{ (⌜sint.Z n < 2 ^ 31 - 31⌝ : IProp GF) }}
    (App (Val (@! GOMAXPROCS)) (Val #n))
  {{ (k : w64), RET #k; True }}

end spec

end Perennial
