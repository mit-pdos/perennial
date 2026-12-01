/-
Shared definitions of the proofs of `github.com/mit-pdos/perennial/goose/testdata/examples/cryptorand`:
its `isPkgInit` (no facts).
-/
module

public import Perennial.Proof.crypto.rand.Base
public import Perennial.Proof.io.Base
public import Perennial.Code.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand
public import Perennial.GeneratedProof.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand :=
  build_get_is_pkg_init_wf

end wps

end github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand

end Perennial
