/-
The default reader keeps the `io.Reader` contract (`io.readerOk`), from the spec of
`reader.Read`: with no condition on its calls and no state, it fills the buffer and never
returns an error.
-/
module

public import Perennial.Spec.crypto.internal.rand.reader__Read
public import Perennial.Proof.io.Reader

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.rand.Assumptions]

/-- **The default reader keeps the reader contract**, with no condition on its calls, no state
and no error (`E` is `False`): `io.ReadFull` of it returns `len(p), nil`. -/
theorem crypto.internal.rand.defaultReader_readerOk
    (wp_Read : crypto.internal.rand.reader.Read.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.rand ⊢
      io.readerOk crypto.internal.rand.defaultReaderOk (fun _ _ => True) (fun _ => emp) (fun _ _ => iprop(False)) := by
  iintro #Hinit
  unfold io.readerOk
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨-, -, Hp⟩ HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hp
  unfold crypto.internal.rand.defaultReaderOk
  iapply wp_Read (zero_val crypto.internal.rand.reader) p xs $$ [Hp]
  · iframe; iexact Hinit
  iintro !> ⟨%ys, %Hys, Hp⟩
  iapply HΦ
  iexists ys
  rw [show xs.drop ys.length = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
  iframe Hp
  isplitr
  · ipureintro; constructor <;> word
  isplitr
  · itrivial
  isplitr
  · unfold io.errAt; ileft; ipureintro; rfl
  · ipureintro; exact io.ptrTyped_nil

end proof

end Perennial
