/-
`time.leadingFraction`'s spec.
-/
module

public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `leadingFraction(s)` (`format.go`): what follows `s`'s leading digits `ds`; the number they
denote and the `float64` `10 ^ len(ds)`, if they are at most 15, or all zeros (for the number). (Of
more digits it stops accumulating once the number would overflow.) -/
abbrev time.leadingFraction.spec : Prop :=
  ∀ (s : GoString),
    {{ (True : IProp GF) }}
      (App (Val (@! time.leadingFraction)) (Val #s))
    {{ (x scale : w64) (rem : GoString), RET (PairV (PairV #x #scale) #rem);
        ⌜rem = s.dropWhile time.isDecDigit ∧
          ((s.takeWhile time.isDecDigit).length ≤ 15 ∨ time.digitsNat (s.takeWhile time.isDecDigit) = 0 →
            x = W64 (time.digitsNat (s.takeWhile time.isDecDigit))) ∧
          ((s.takeWhile time.isDecDigit).length ≤ 15 →
            ieee754.binary64.decode scale =
              .finite false ((10 ^ (s.takeWhile time.isDecDigit).length : Nat) : Rat))⌝ }}

end spec

end Perennial
