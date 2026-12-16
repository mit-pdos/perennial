/- Specification of `math/big.Int.SetString`. -/
module

public import Perennial.Proof.math.big.ScanInteger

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

/-- Parse the whole input with an optional sign. For base zero, check the inferred base. -/
abbrev math.big.Int.SetString.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (s : GoString) (base : w64), math.big.validBase base →
    s.length < 2^63 → math.big.ordinaryRadix (math.big.parseNumber (sint.nat base) s).base →
    let n := math.big.parseInt (sint.nat base) s
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p x }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"SetString")) (Val #s)) (Val #base))
    {{ RET (PairV #(if n.isSome then p else null) #n.isSome); math.big.parseState p n }}

end spec

end Perennial
