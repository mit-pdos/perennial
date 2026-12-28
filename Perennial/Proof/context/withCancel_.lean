/-
The proof of `context.withCancel`: `wp_withCancelX_of` (`WithCancelX.lean`) at the context errors.
-/
module

public import Perennial.Spec.context.withCancel_
public import Perennial.Proof.context.WithCancelX

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

theorem context.withCancel.wp_proof :
    context.withCancel.spec (GF := GF) (hG := hG) := fun parent P Pre A Hprop => by
  iintro %Φ ⟨#Hpkg, #Hcci, Hpre⟩ HΦ
  iapply wp_withCancelX_of parent P Pre iprop(True) (CtxErrs.std A) (fun c γ => by
    iintro %Φ H HΦ
    iapply Hprop c γ $$ H
    inext
    iintro Hf
    iapply HΦ
    iframe Hf) $$ [$Hpkg $Hcci $Hpre]
  inext
  iintro %c %γ ⟨#Hc, #Hf, -⟩
  iapply HΦ
  iframe #

end proof

end Perennial
