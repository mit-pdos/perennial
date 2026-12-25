/-
`time.leadingInt`'s spec (its `string` instance).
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

/-- `leadingInt(s)` (`format.go`) of a string: the number that `s`'s leading digits denote (0 if there
are none) and what follows them; if that number exceeds `2 ^ 63`, `errLeadingInt`. -/
abbrev time.leadingInt.spec : Prop :=
  ∀ (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
      (App (Val #(functions time.leadingInt [go.string])) (Val #s))
    {{ (x : w64) (rem : GoString) (err : GoInterface), RET (PairV (PairV #x #rem) #err);
        ⌜if time.digitsNat (s.takeWhile time.isDecDigit) ≤ 2 ^ 63 then
            x = W64 (time.digitsNat (s.takeWhile time.isDecDigit)) ∧ rem = s.dropWhile time.isDecDigit ∧
              err = interface.nil
          else x = W64 0 ∧ rem = [] ∧ err ≠ interface.nil⌝ }}

end spec

end Perennial
