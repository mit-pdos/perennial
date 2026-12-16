/-
The specification of `math/big.byteReader.ReadByte`.
-/
module

public import Perennial.Proof.math.big.Base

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

/-- Return the low byte of the rune. Propagate read failures and reject non-byte runes. -/
abbrev math.big.byteReader.ReadByte.spec : Prop :=
  ∀ (r : GoInterfaceOk) (P : IProp GF) (Q : w32 → w64 → GoInterface → IProp GF),
    {{ P }}
      (App (Val #(methods r.ty go!"ReadRune" r.v)) (Val #()))
    {{ (ch : w32) (size : w64) (err : GoInterface), RET (PairV (PairV #ch #size) #err); Q ch size err }} →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ P }}
      (App (Val (math.big.byteReader.mk (interface.ok r) @!! math.big.byteReader.ty @!! go!"ReadByte")) (Val #()))
    {{ (b : w8) (e : GoInterface), RET (PairV #b #e);
        ∃ (ch : w32) (size : w64) (err : GoInterface), Q ch size err ∗
          ⌜b = W8 (sint.Z ch) ∧
            (if size ≠ W64 1 ∧ err = interface.nil then e ≠ interface.nil else e = err)⌝ }}

end spec

end Perennial
