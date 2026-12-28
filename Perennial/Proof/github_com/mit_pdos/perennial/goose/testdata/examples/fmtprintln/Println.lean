/-
The proof of `github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Println`: `fmt.Fprintln`'s output is exact for strings
and integers (`fmt.PrintlnOut`), so the panic is unreachable.
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Println
public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record__Write
public import Perennial.Spec.fmt.Fprintln

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Assumptions]

/-- The operands `"a", 12, "b c"`. -/
private abbrev operands : List GoInterface :=
  [interface.mkOk go.string #(go!"a"), interface.mkOk go.int #(W64 12),
    interface.mkOk go.string #(go!"b c")]

private theorem println_exact {out : GoString} (h : fmt.PrintlnOut operands out) :
    out = go!"a 12 b c\n" := by
  obtain ⟨s, h, rfl⟩ := h
  -- the last operand of a list, split off by `snoc`
  have snoc_inv : ∀ (ys : List GoInterface) (y : GoInterface) (t : GoString), ys ≠ [] →
      fmt.PrintlnSep (ys ++ [y]) t → ∃ t' o, t = t' ++ [W8 32] ++ o ∧ fmt.PrintlnSep ys t' ∧
        fmt.SprintfOut go!"%v" [y] o := by
    intro ys y t hne h
    generalize hZ : ys ++ [y] = Z at h
    cases h with
    | nil => simp at hZ
    | one x o ho =>
      exfalso
      have := congrArg List.length hZ
      simp at this
      exact hne this
    | snoc xs x s o hxs hs ho =>
      obtain ⟨rfl, h1⟩ := List.append_inj' hZ rfl
      cases h1
      exact ⟨s, o, rfl, hs, ho⟩
  have one_inv : ∀ (y : GoInterface) (t : GoString), fmt.PrintlnSep [y] t →
      fmt.SprintfOut go!"%v" [y] t := by
    intro y t h
    generalize hZ : [y] = Z at h
    cases h with
    | nil => cases hZ
    | one x o ho => cases hZ; exact ho
    | snoc xs x s o hxs hs ho =>
      exfalso
      have := congrArg List.length hZ
      simp at this
      exact hxs this
  obtain ⟨t1, o3, rfl, h, h3⟩ := snoc_inv [interface.mkOk go.string #(go!"a"),
    interface.mkOk go.int #(W64 12)] _ _ (by simp) h
  obtain ⟨t2, o2, rfl, h, h2⟩ := snoc_inv [interface.mkOk go.string #(go!"a")] _ _ (by simp) h
  have h1 := one_inv _ _ h
  rw [fmt.SprintfOut.v_string _ _ h1, fmt.SprintfOut.v_string _ _ h3]
  obtain ⟨o, rfl, h4⟩ := fmt.SprintfOut.int_inv (f := [W8 118]) (rest := []) (w := 0) (z := 12)
    (by decide) (.int (W64 12)) (fmt.IntArgValue.uniq_int (W64 12)) h2
  have h12 : fmt.decimalPad 0 12 = go!"12" := by
    rw [fmt.decimalPad_zero, fmt.decimal, ite_eq_right (by decide), show (12 : Int).natAbs = 12 from rfl,
      fmt.decimalNat_of_ge (by decide), fmt.decimalNat_of_lt (by decide)]
    rfl
  rw [fmt.SprintfOut.done_inv h4, h12]
  rfl

theorem github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Println.wp_proof
    (wp_record_Write : github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.Write.spec (GF := GF) (hG := hG))
    (wp_Fprintln : fmt.Fprintln.spec (GF := GF) (hG := hG)) :
    github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Println.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface) operands
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply (wp_Fprintln (interface.mkOk (go.GoType.PointerType github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.ty) #«$r0_ptr»)
      _ operands (DFrac.own 1) iprop(«$r0_ptr» ↦ (zero_val github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record)) iprop(True)
      (fun s _ _ => iprop(«$r0_ptr» ↦ (github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.mk s))))
    $$ [Hsl «$r0»] as %n %err ⟨-, -, %s, %Hs, Hr⟩
  · iframe Hsl
    isplitr
    · iapply fmt.printArgsOk_of_argsWf
      exact .cons_string _ _ (.cons_int _ _ _ (.int (W64 12)) (.cons_string _ _ .nil))
    isplitr; · itrivial
    iframe «$r0»
    iexists _
    isplitr; · ipureintro; rfl
    unfold fmt.writeSpecOf
    iintro %sl' %bs %Φ' - HP Hsl HΦ
    iapply wp_record_Write «$r0_ptr» _ sl' bs $$ [$HP $Hsl]
    inext
    iintro ⟨HP, Hsl⟩
    iapply HΦ $$ Hsl
    iexact HP
  rw [println_exact Hs]
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
