/-
The specification of `math/big.scanSign`.
-/
module

public import Perennial.Proof.math.big.Scanner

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

/-- Consume an optional sign. End of input returns the scanner's error. -/
abbrev math.big.scanSign.spec : Prop :=
  ∀ (r : GoInterfaceOk) (S : Nat → IProp GF) (bs : List w8) (eof : GoInterfaceOk) (i : Nat),
    {{ math.big.scanner r S bs eof ∗ S i }}
      (App (Val (@! scanSign)) (Val #(interface.ok r)))
    {{ (neg : Bool) (err : GoInterface), RET (PairV #neg #err);
        ⌜neg = decide (bs[i]? = some (W8 45)) ∧
          err = (if bs[i]? = none then interface.ok eof else interface.nil)⌝ ∗
        S (if bs[i]? = some (W8 45) ∨ bs[i]? = some (W8 43) then i+1 else i) }}

end spec

end Perennial
