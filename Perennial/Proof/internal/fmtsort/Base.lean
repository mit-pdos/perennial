/-
Package initialization of `internal/fmtsort`: its `isPkgInit`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.cmp.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.slices.Base
public import Perennial.Code.internal.fmtsort
public import Perennial.GeneratedProof.internal.fmtsort

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.fmtsort

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.internal.fmtsort :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.internal.fmtsort :=
  build_get_is_pkg_init_wf

end init

end internal.fmtsort

end Perennial
