/-
`strings.trimRightByte`'s spec.
-/
module

public import Perennial.Proof.strings.TrimCutsetDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

/-- `trimRightByte(s, c)`: `s` without its longest suffix of bytes `c`. -/
abbrev strings.trimRightByte.spec : Prop :=
  ∀ (s : GoString) (c : w8),
    {{ (True : IProp GF) }}
      (App (App (Val (@! trimRightByte)) (Val #s)) (Val #c))
    {{ RET #(strings.dropRightWhile (fun b => decide (b = c)) s); True }}

end spec

end Perennial
