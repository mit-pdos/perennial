/- Specification of `math/big.Int.Scan`. -/
module

public import Perennial.Proof.math.big.ScanFormat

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

/-- Scan after skipping whitespace, with single-byte runes and an explicit end of input. -/
abbrev math.big.Int.Scan.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (verb : w32) (r : GoInterfaceOk) (P : IProp GF) (S : Nat → IProp GF)
    (bs : List w8) (eof : Loc), bs.length < 2^63 →
    (∀ b, math.big.verbBase verb = some b → math.big.ordinaryRadix (math.big.parseNumber (sint.nat b) bs).base) →
    ({{ P }} (App (Val #(methods r.ty go!"SkipSpace" r.v)) (Val #())) {{ RET #(); S 0 }}) →
    math.big.runeStream (hG := hG) r S bs eof →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ globalAddr io.EOF ↦□ interface.ok (math.big.endOfInput eof) ∗
        math.big.ownInt p x ∗ P }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Scan"))
        (Val #(interface.ok r))) (Val #verb))
    {{ (err : GoInterface), RET #err; math.big.verbResult p x verb bs S err }}

end spec

end Perennial
