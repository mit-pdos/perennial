/-
Shared definitions of the proofs of `internal/strconv`: its `isPkgInit`, and the model of
`ParseBool`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.GeneratedProof.internal.strconv
public import Perennial.Proof.math.bits.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.strconv

/-- The boolean `ParseBool` reads from a string: `1`, `t`, `T`, `TRUE`, `true`, `True` are
true, `0`, `f`, `F`, `FALSE`, `false`, `False` false; any other string is an error. -/
def parseBool (s : GoString) : Option Bool :=
  if s ∈ [go!"1", go!"t", go!"T", go!"true", go!"TRUE", go!"True"] then some true
  else if s ∈ [go!"0", go!"f", go!"F", go!"false", go!"FALSE", go!"False"] then some false
  else none

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- The package-initialized state (persistent; Go never writes these variables after
initialization): what formatting a `float64` reads. `optimize` is `true`, `float64info` is the
format of a `float64`, and `pow10Tab` has its 696 entries (only their number is kept: what
`pow10`'s indexing needs). -/
abbrev isInit : IProp GF :=
  iprop("#Hoptimize" ∷ globalAddr optimize ↦□ true ∗
  "#Hfloat64info" ∷ globalAddr float64info ↦□ floatInfo.mk (W64 52) (W64 11) (W64 (-1023)) ∗
  "#Hpow10Tab" ∷ ∃ tab : GoArray uint128 696, globalAddr pow10Tab ↦□ tab ∗ ⌜tab.arr.length = 696⌝)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.internal.strconv :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.internal.strconv :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.internal.strconv ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.internal.strconv

end wps

end internal.strconv

end Perennial
