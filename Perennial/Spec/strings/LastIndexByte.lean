/-
`strings.LastIndexByte`'s spec.
-/
module

public import Perennial.Proof.strings.Base
public import Perennial.Spec.internal.bytealg.LastIndexByteString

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

/-- `strings.LastIndexByte(s, c)`: the last index of `c` in `s`, or `-1` (and `s`'s length is an
`int`, so the result is not wrapped). It reads no package variable, so it needs no initialized
package. -/
abbrev strings.LastIndexByte.spec : Prop :=
  ∀ (s : GoString) (c : w8),
    {{ (True : IProp GF) }}
      (App (App (Val (@! LastIndexByte)) (Val #s)) (Val #c))
    {{ RET #(W64 (internal.bytealg.lastIndexByte s c)); ⌜s.length < 2 ^ 63⌝ }}

end spec

end Perennial
