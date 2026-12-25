/-
`(*multiWriter).Write`'s spec.
-/
module

public import Perennial.Proof.io.Writer

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : io.Assumptions]

/-- `t.Write(p)` of the `*multiWriter` `l` that writes to `ws`: it calls `Write(p)` of each in turn.
`S i` is the client's state after the first `i` have written all of `p`; the call of writer `i` takes
`S i` to `S (i + 1)` if it writes all of `p` without an error, else to `E i n err` (`io.writeOr`).
(One state for all the writers, not one each, so that the same writer may occur twice.) It returns
`len(p), nil` once every writer has written, or stops at the first writer `i` that has not: with
its `n`, and its error, or `ErrShortWrite` (`sw`, which `io.isInit` holds) if it returned none. No
writer is `nil` (Go panics). -/
abbrev io.multiWriter.Write.spec : Prop :=
  ∀ (l : Loc) (dq dq' : DFrac) (ws : List GoInterfaceOk) (p : GoSlice) (bs : List w8)
    (sw : GoInterface) (S : Nat → IProp GF) (E : Nat → w64 → GoInterface → IProp GF),
  {{ io.ownMultiWriter l dq (ws.map interface.ok) ∗ p ↦*{dq'} bs ∗
      globalAddr io.ErrShortWrite ↦□ sw ∗ S 0 ∗
      [∗list] i ↦ w ∈ ws, io.writeSpec w p dq' bs (S i) (io.writeOr p.len (S (i + 1)) (E i)) }}
    (App (Val #(methods (go.GoType.PointerType io.multiWriter.ty) go!"Write" #l)) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      io.ownMultiWriter l dq (ws.map interface.ok) ∗ p ↦*{dq'} bs ∗
      ((⌜n = p.len ∧ err = interface.nil⌝ ∗ S ws.length) ∨
        ∃ (i : Nat) (e : GoInterface), ⌜i < ws.length ∧ ¬ (n = p.len ∧ e = interface.nil) ∧
          (e = interface.nil → err = sw) ∧ (e ≠ interface.nil → err = e)⌝ ∗ E i n e) }}

end spec

end Perennial
