/-
`==` of two interfaces of the same dynamic type panics in Go when that type is not comparable,
whatever the values (`interfaceCompareUncomparable`, `interface_compare.go`; its Go test sees the
panic). A proof that it returns must fail, as must finding that its type is comparable:
`fail_if_success` errors if either goes through.
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
open github_com.mit_pdos.perennial.goose.testdata.examples.semantics

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

example : True := by
  fail_if_success
    have : TestFunOk (GF := GF) interfaceCompareUncomparable := by semantics_auto
  trivial

example : True := by
  fail_if_success
    have : ⟦CheckComparable cmpList.ty, #()⟧ ⤳ #() := inferInstance
  trivial

-- the same search succeeds for comparable types
example : ⟦CheckComparable cmpNested.ty, #()⟧ ⤳ #() := inferInstance
example : ⟦CheckComparable cmpArray.ty, #()⟧ ⤳ #() := inferInstance
example : ⟦CheckComparable cmpUnsafe.ty, #()⟧ ⤳ #() := inferInstance

end Perennial
