/- Specification of `math/big.Int.Format`. -/
module

public import Perennial.Proof.math.big.FormatInteger
public import Perennial.Spec.math.big.nat__itoa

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

/-- Binary, octal, decimal and hexadecimal formatting with flags, padding, precision and width.
For a nonnil receiver, the postcondition specifies all bytes presented to the writer. -/
abbrev math.big.Int.Format.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (r : GoInterfaceOk) (ch : w32),
    math.big.textDomain x.natAbs ((math.big.outputBase ch).getD (W64 10)) →
    ∀ (opt : math.big.FormatOptions) (S : GoString → IProp GF),
    math.big.FormatSession (hG := hG) r S opt → ∀ out,
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.optionalInt p x ∗ S out }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Format"))
        (Val #(interface.ok r))) (Val #ch))
    {{ RET #(); math.big.optionalInt p x ∗ ∃ s : GoString,
        S (out ++ s) ∗ ⌜math.big.formatResult (hG := hG) opt p x ch s⌝ }}

end spec

end Perennial
