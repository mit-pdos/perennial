/-
The proof of `github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Fill`: the default reader keeps the reader contract with no error
(`crypto.internal.rand.defaultReader_readerOk`), so `io.ReadFull` returns `16, nil` and the
panic is unreachable.
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Fill
public import Perennial.Spec.io.ReadFull
public import Perennial.Spec.crypto.internal.rand.reader__Read
public import Perennial.Proof.crypto.internal.rand.ReaderOk

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Fill.wp_proof
    (wp_ReadFull : io.ReadFull.spec (GF := GF) (hG := hG))
    (wp_reader_Read : crypto.internal.rand.reader.Read.spec (GF := GF) (hG := hG)) :
    github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Fill.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave Hrand := crypto.rand.isInitialized_access $$ []
  · iPkgInit
  unfold crypto.rand.isInitialized
  icases Hrand with #HR
  ihave #Hro := crypto.internal.rand.defaultReader_readerOk wp_reader_Read $$ []
  · iPkgInit
  ihave Hio := io.isInit_access $$ []
  · iPkgInit
  icases Hio with ⟨-, -, -, -, HEOF, HUEOF, -⟩
  iunfold errors.newVar at HEOF
  iunfold errors.newVar at HUEOF
  icases HEOF with ⟨%xeof, #HEOF, -⟩
  icases HUEOF with ⟨%xueof, #HUEOF, -⟩
  wp_auto
  wp_apply (wp_slice_make2 (V := w8)) as %sl ⟨Hb, Hcap⟩
  · ipureintro; word
  unfold crypto.internal.rand.defaultReader
  wp_apply (wp_ReadFull crypto.internal.rand.defaultReaderOk (fun _ _ => True) (fun _ => emp)
      (fun _ _ => iprop(False)) [] sl _ _ _) $$ [$Hb] as %n %err ⟨%ys, %Hn, Hb, -, #Hres⟩
  · iframe Hro HEOF HUEOF
    ipureintro; intros; trivial
  unfold io.readFullRes
  icases Hres with (%Hok | ⟨%e, -, #Hf⟩)
  · obtain ⟨Hys, rfl⟩ := Hok
    wp_auto
    iapply HΦ
    iexists ys
    simp only [List.length_replicate] at Hys
    rw [Hys, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
    iframe Hb
    ipureintro; rfl
  · iexfalso; iexact Hf

end proof

end Perennial
