/-
`strings.ToUpper`'s spec.
-/
module

public import Perennial.Proof.strings.Base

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

/-- **`strings.ToUpper(s)`** of an ASCII string: `s` with each letter `a` to `z` in upper case. Only
ASCII strings are covered: for any other the function calls `Map(unicode.ToUpper, s)`, whose result is
what the table `unicode.CaseRanges` says of each rune, and no spec states that. (The bound: the result
is written to a `Builder`, whose specs ask for it.) -/
abbrev strings.ToUpper.spec : Prop :=
  ∀ (s : GoString), (∀ c ∈ s, c.toNat < 128) → s.length < 2 ^ 61 →
    {{ (True : IProp GF) }}
      (App (Val (@! ToUpper)) (Val #s))
    {{ RET #(s.map fun c : w8 => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c - 32 else c); True }}

end spec

end Perennial
