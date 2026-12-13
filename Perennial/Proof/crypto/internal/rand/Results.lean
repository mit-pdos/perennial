/-
Results of `crypto/internal/rand` derived from the linked ones: the default reader keeps the
reader contract (`crypto.internal.rand.wp_defaultReader_readerOk`).
-/
module

public import Perennial.Proof.crypto.internal.rand.Link
public import Perennial.Proof.crypto.internal.rand.ReaderOk

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.rand.Assumptions]

/-- **The default reader (`crypto/rand.Reader`'s value) is an `io.Reader` that never fails**: it
keeps the reader contract with no condition on its calls, no state and no error, so
`io.ReadFull` of it returns `len(p), nil`. -/
theorem crypto.internal.rand.wp_defaultReader_readerOk :
    isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.rand ⊢
      io.readerOk crypto.internal.rand.defaultReaderOk (fun _ _ => True) (fun _ => emp) (fun _ _ => iprop(False)) :=
  crypto.internal.rand.defaultReader_readerOk crypto.internal.rand.reader.wp_Read

end results

end Perennial
