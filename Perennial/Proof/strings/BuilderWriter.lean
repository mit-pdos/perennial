/-
A `*strings.Builder` as the `io.Writer` of `fmt.Fprintf` (`fmt.writeSpec`).
-/
module

public import Perennial.Spec.strings.Builder__Write
public import Perennial.Proof.fmt.Args

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

/-- **A `*Builder` that has accumulated `s0` is a writer for `fmt.Fprintf`**: its `Write` of the
bytes `s` appends them (`strings.Builder.Write.spec`) and returns `len(s), nil`. -/
theorem strings.Builder.writeSpec (hWrite : strings.Builder.Write.spec (GF := GF) (hG := hG))
    (l : Loc) (s0 : GoString) :
    ⊢ fmt.writeSpec (GF := GF) ⟨go.GoType.PointerType strings.Builder.ty, #l⟩
      (strings.ownBuilder l s0)
      (fun s n err => iprop(⌜n = W64 (s.length : Int) ∧ err = interface.nil⌝ ∗
        strings.ownBuilder l (s0 ++ s))) := by
  unfold fmt.writeSpec
  iintro %sl %s %Φ HP Hsl HΦ
  iapply hWrite l s0 sl s (DFrac.own 1) $$ [$HP $Hsl]
  inext
  iintro ⟨HP, Hsl⟩
  iapply HΦ $$ Hsl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iexact HP

end proof

end Perennial
