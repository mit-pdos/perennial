/-
Results of `encoding/binary` derived from the linked ones, under their old names: the value
methods of `littleEndian` and `bigEndian` (`wp_littleEndian_Uint64`, ..., the Link's
`littleEndian.wp_Uint64`, ...).
-/
module

public import Perennial.Proof.encoding.binary.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

namespace encoding.binary

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.binary.Assumptions]

/-- `littleEndian.wp_Uint64` under its old name. -/
theorem wp_littleEndian_Uint64 : littleEndian.Uint64.spec (GF := GF) (hG := hG) :=
  littleEndian.wp_Uint64

/-- `littleEndian.wp_PutUint64` under its old name. -/
theorem wp_littleEndian_PutUint64 : littleEndian.PutUint64.spec (GF := GF) (hG := hG) :=
  littleEndian.wp_PutUint64

/-- `littleEndian.wp_Uint32` under its old name. -/
theorem wp_littleEndian_Uint32 : littleEndian.Uint32.spec (GF := GF) (hG := hG) :=
  littleEndian.wp_Uint32

/-- `littleEndian.wp_PutUint32` under its old name. -/
theorem wp_littleEndian_PutUint32 : littleEndian.PutUint32.spec (GF := GF) (hG := hG) :=
  littleEndian.wp_PutUint32

/-- `bigEndian.wp_Uint64` under its old name. -/
theorem wp_bigEndian_Uint64 : bigEndian.Uint64.spec (GF := GF) (hG := hG) :=
  bigEndian.wp_Uint64

/-- `bigEndian.wp_PutUint64` under its old name. -/
theorem wp_bigEndian_PutUint64 : bigEndian.PutUint64.spec (GF := GF) (hG := hG) :=
  bigEndian.wp_PutUint64

/-- `bigEndian.wp_Uint32` under its old name. -/
theorem wp_bigEndian_Uint32 : bigEndian.Uint32.spec (GF := GF) (hG := hG) :=
  bigEndian.wp_Uint32

/-- `bigEndian.wp_PutUint32` under its old name. -/
theorem wp_bigEndian_PutUint32 : bigEndian.PutUint32.spec (GF := GF) (hG := hG) :=
  bigEndian.wp_PutUint32

end results

end encoding.binary

end Perennial
