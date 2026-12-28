/-
`==` of two arrays panics in Go when it reaches two interfaces of the same dynamic type and that type
is not comparable (`arrayCompareUncomparableElem`, `array_compare.go`), and so does `==` of two
interfaces that hold arrays of such a type, even empty ones (`interfaceCompareUncomparableArray`);
their Go test sees the panics. A proof that they return must fail: `fail_if_success` errors if it goes
through. Go does not compile `==` of arrays of a type that is not comparable: it has no step here.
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
    have : TestFunOk (GF := GF) arrayCompareUncomparableElem := by semantics_auto
  trivial

example : True := by
  fail_if_success
    have : TestFunOk (GF := GF) interfaceCompareUncomparableArray := by semantics_auto
  trivial

example (n : Int) (a b : GoArray cmpList n) : True := by
  fail_if_success
    have := go.go_eq_array n cmpList.ty #a #b
  trivial

-- the same rule applies to comparable types
example (n : Int) (a b : GoArray cmpNested n) : True := by
  have := go.go_eq_array n cmpNested.ty #a #b
  trivial

end Perennial
