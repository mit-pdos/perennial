/-
The proof of `fmt.Fprintln` (Go's: a printer from `newPrinter`, `pp.doPrintln`, the writer's
`writeSpec` lent the buffer, `pp.free`), with the Go model's `pp.doPrintln`
(`goose/model/overlay/fmt`): Go's, with the model printer's `printOperand` for `p.printArg(arg, 'v')`
(`fmt.wp_printOperand`, `Perennial/Proof/fmt/PrintArgs.lean`).
-/
module

public import Perennial.Spec.fmt.Fprintln
public import Perennial.Spec.fmt.newPrinter
public import Perennial.Spec.fmt.buffer__writeString
public import Perennial.Spec.fmt.buffer__writeByte
public import Perennial.Spec.fmt.pp__free

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

/-- The model's `p.doPrintln(a)`: appends to the printer's buffer the operands as `%v` prints them, a
space between every two, and a newline (`fmt.PrintlnOut`), calling of each what Go's `printArg` calls. -/
theorem fmt.wp_pp_doPrintln
    (wp_writeString : fmt.buffer.writeString.spec (GF := GF) (hG := hG))
    (wp_writeByte : fmt.buffer.writeByte.spec (GF := GF) (hG := hG))
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG))
    (p : Loc) (bs : GoString) (args_sl : GoSlice) (xs : List GoInterface) (dq : DFrac)
    (R : IProp GF) :
    {{ fmt.isPrinterAny p bs ∗ args_sl ↦*{dq} xs ∗ ([∗list] x ∈ xs, fmt.printArgOk R x) ∗ R }}
      (App (Val (p @!! go.GoType.PointerType fmt.pp.ty @!! go!"doPrintln")) (Val #args_sl))
    {{ RET #(); ∃ s : GoString, ⌜fmt.PrintlnOut xs s⌝ ∗ fmt.isPrinterAny p (bs ++ s) ∗
        args_sl ↦*{dq} xs ∗ R }} := by
  wp_start as ⟨Hp, Hsl, #Hok, HR⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hsl
  unfold fmt.isPrinterAny fmt.isPrinter fmt.isPrinterA
  icases Hp with ⟨%hnn, %F, %wid, %prec, %x', Hb, Hrest⟩
  ihave IH : iprop(∃ (n k : w64) (xv : GoInterface) (r : GoString),
      "i" ∷ i_ptr ↦ n ∗
      "argNum" ∷ argNum_ptr ↦ k ∗
      "arg" ∷ arg_ptr ↦ xv ∗
      "HR" ∷ R ∗
      "Hb" ∷ fmt.bufferOwn (GF := GF) (p.[fmt.pp, go!"buf"]) (bs ++ r) ∗
      "%Hr" ∷ ⌜fmt.PrintlnSep (xs.take (sint.nat n)) r⌝ ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (xs.length : Int)⌝) $$ [i argNum arg HR Hb]
  · iexists _, _, _, []
    simp only [List.append_nil]
    iframe
    ipureintro
    exact ⟨.nil, by word, by word⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < xs.length := by word
    obtain ⟨x, Hx⟩ : ∃ x, xs[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Htake : xs.take (sint.nat n + 1) = xs.take (sint.nat n) ++ [x] := by
      rw [List.take_add_one, Hx]; rfl
    simp only [show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z args_sl.len from ⟨Hn.1, Hif⟩]
    wp_apply wp_load_slice_index args_sl (sint.Z n) xs dq x Hn.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hx
    try wp_auto
    ihave #Hx := (show ([∗list] y ∈ xs, fmt.printArgOk (GF := GF) R y) ⊢ fmt.printArgOk R x from
      BigSepL.bigSepL_lookup (Φ := fun _ y => fmt.printArgOk (GF := GF) R y) Hx) $$ Hok
    wp_if_destruct
    · wp_apply wp_writeByte $$ Hb as Hb
      try wp_auto
      wp_apply (fmt.wp_printOperand wp_Choose wp_ChooseUint64 wp_writeString _ _ x R) $$ [$Hb $HR]
        as ⟨%o, %Ho, Hb, HR⟩
      · iexact Hx
      wp_for_post
      iframe
      iexists _, _, _, (r ++ [W8 32] ++ o)
      simp only [List.append_assoc]
      iframe
      ipureintro
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      refine ⟨?_, by word, by word⟩
      rw [hn1, Htake, ← List.append_assoc]
      refine .snoc _ x r o ?_ Hr Ho
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      word
    · wp_apply (fmt.wp_printOperand wp_Choose wp_ChooseUint64 wp_writeString _ _ x R) $$ [$Hb $HR]
        as ⟨%o, %Ho, Hb, HR⟩
      · iexact Hx
      wp_for_post
      iframe
      have h0 : sint.nat n = 0 := by word
      have hr0 : r = [] := by
        rw [h0, List.take_zero] at Hr
        generalize hl : ([] : List GoInterface) = l at Hr
        cases Hr with
        | nil => rfl
        | one => cases hl
        | snoc => simp at hl
      iexists _, _, _, o
      rw [hr0, List.append_nil]
      iframe
      ipureintro
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      refine ⟨?_, by word, by word⟩
      rw [hn1, Htake, h0, List.take_zero, List.nil_append]
      exact .one x o Ho
  · try wp_auto
    wp_apply wp_writeByte $$ Hb as Hb
    try wp_auto
    iapply HΦ
    iexists (r ++ [W8 10])
    simp only [List.append_assoc]
    iframe
    isplitr
    · ipureintro
      have : xs.take (sint.nat n) = xs := List.take_of_length_le (by word)
      rw [this] at Hr
      exact ⟨r, Hr, rfl⟩
    · ipureintro; exact hnn

theorem fmt.Fprintln.wp_proof
    (wp_newPrinter : fmt.newPrinter.spec (GF := GF) (hG := hG))
    (wp_writeString : fmt.buffer.writeString.spec (GF := GF) (hG := hG))
    (wp_writeByte : fmt.buffer.writeByte.spec (GF := GF) (hG := hG))
    (wp_free : fmt.pp.free.spec (GF := GF) (hG := hG))
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG)) :
    fmt.Fprintln.spec (GF := GF) (hG := hG) := by
  intro w args_sl xs dq P R Q
  wp_start as ⟨Hsl, #Hok, HR, HP, %ii, %Hw, HW⟩
  subst Hw
  wp_auto
  wp_apply wp_newPrinter as %p Hp
  wp_apply (fmt.wp_pp_doPrintln wp_writeString wp_writeByte wp_Choose wp_ChooseUint64 p [] args_sl xs dq R) $$ [$Hp $Hsl $Hok $HR]
    as ⟨%s, %Hs, Hp, Hsl, HR⟩
  try wp_auto
  unfold fmt.isPrinterAny fmt.isPrinter fmt.isPrinterA
  icases Hp with ⟨%hnn, %F, %wid, %prec, %x', Hb, Hrest⟩
  unfold fmt.bufferOwn
  icases Hb with ⟨%sl, Hb, Hbs, Hcap⟩
  wp_auto
  wp_bind (App (Val #(methods ii.ty go!"Write" ii.v)) (Val #sl))
  iunfold fmt.writeSpecOf at HW
  iapply HW $$ [] HP Hbs
  · ipureintro; exact Hs
  inext
  iintro %n %err Hbs HQ
  wp_auto
  wp_apply wp_free p ([] ++ s) $$ [Hb Hbs Hcap Hrest]
  · iframe
    unfold fmt.isPrinterAny fmt.isPrinter fmt.isPrinterA fmt.bufferOwn
    isplitr
    · ipureintro; exact hnn
    iexists F, wid, prec, x'
    iframe
  try wp_auto
  iapply HΦ
  iframe
  ipureintro
  exact Hs

end proof

end Perennial
