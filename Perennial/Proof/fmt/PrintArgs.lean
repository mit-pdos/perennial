/-
What `fmt.Fprint`'s spec needs of its operands (`printArgOk R`): each is printed under `%v` by Go's
`printArg`, calling at most its `Error()` or `String()`, which may need a resource `R` the caller
lends (and gets back); and the spec of the model's `visitArg` under `%v` for such an operand.
-/
module

public import Perennial.Proof.fmt.DoPrintf
public import Perennial.Spec.bytes.Buffer__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace fmt

section println
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- `PrintlnSep xs out`: `out` is a possible output of the operands `xs`, each as a bare `%v` prints
it (`SprintfOut`), with a space between every two. -/
inductive PrintlnSep : List GoInterface → GoString → Prop
  | nil : PrintlnSep [] []
  | one (x : GoInterface) (o : GoString) : SprintfOut go!"%v" [x] o → PrintlnSep [x] o
  | snoc (xs : List GoInterface) (x : GoInterface) (s o : GoString) :
      xs ≠ [] → PrintlnSep xs s → SprintfOut go!"%v" [x] o → PrintlnSep (xs ++ [x]) (s ++ [W8 32] ++ o)

/-- `PrintlnOut xs out`: `out` is a possible output of `fmt.Fprintln` of the operands `xs`: each as a
bare `%v` prints it, a space between every two, and a newline. -/
def PrintlnOut (xs : List GoInterface) (out : GoString) : Prop :=
  ∃ s, PrintlnSep xs s ∧ out = s ++ [W8 10]

end println

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

/-- `writeSpec` for the byte strings of `ok` only: the method `Write` of `ii`, called once with `P` and
a slice of bytes `bs` with `ok bs`. What a function whose output is known to be of `ok` needs of its
writer, so that a `Write` that asks something of the bytes it is given has it. -/
def writeSpecOf (ok : GoString → Prop) (ii : GoInterfaceOk) (P : IProp GF)
    (Q : GoString → w64 → GoInterface → IProp GF) : IProp GF :=
  iprop(∀ (sl : GoSlice) (bs : GoString) (Φ : val → IProp GF),
    ⌜ok bs⌝ -∗ P -∗ sl ↦* bs -∗
    ▷ (∀ (n : w64) (err : GoInterface), sl ↦* bs -∗ Q bs n err -∗ Φ (PairV #n #err)) -∗
    WP (App (Val #(methods ii.ty go!"Write" ii.v)) (Val #sl)) {{ Φ }})

/-- A `Write` of any bytes is one of the bytes of `ok`. -/
theorem writeSpecOf_of_writeSpec (ok : GoString → Prop) (ii : GoInterfaceOk) (P : IProp GF)
    (Q : GoString → w64 → GoInterface → IProp GF) :
    writeSpec (GF := GF) ii P Q ⊢ writeSpecOf ok ii P Q := by
  unfold writeSpec writeSpecOf
  iintro HW %sl %bs %Φ - HP Hsl HΦ
  iapply HW $$ HP Hsl HΦ

/-- Method `m` of the interface value `ii`, called with no arguments, given `R`, returns some string
and gives `R` back (persistently: the spec may be used for several calls). `stringMethodSpec` is the
case `R = True` (`stringMethodSpecR_of_stringMethodSpec`). -/
def stringMethodSpecR (ii : GoInterfaceOk) (m : GoString) (R : IProp GF) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, R -∗ ▷ (∀ s : GoString, R -∗ Φ #s) -∗
    WP (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ Φ }})

instance stringMethodSpecR_persistent (ii : GoInterfaceOk) (m : GoString) (R : IProp GF) :
    Persistent (stringMethodSpecR (GF := GF) ii m R) := by
  unfold stringMethodSpecR; infer_instance

theorem stringMethodSpecR_of_stringMethodSpec (ii : GoInterfaceOk) (m : GoString) (R : IProp GF) :
    stringMethodSpec (GF := GF) ii m ⊢ stringMethodSpecR ii m R := by
  unfold stringMethodSpec stringMethodSpecR
  iintro #H
  imodintro
  iintro %Φ HR HΦ
  iapply H
  inext
  iintro %s
  iapply HΦ $$ HR

/-- **One operand of `Fprint`**, printed under `%v` (Go's `printArg(arg, 'v')`), calling at most
a method whose spec needs the lent resource `R`: `nil`; an `ArgWf` value (Go calls no method of
it); a value without a `Format` method whose `Error() string` has `stringMethodSpecR` (Go's
`handleMethods` calls `Error()`); or a value with neither a `Format` nor an `Error` method, nor
`CanInterface` (not a `reflect.Value`), whose `String() string` has it (Go calls `String()`). A
panic of the method, which Go's `catchPanic` would recover, is ruled out by the WP (the model is
stuck there). -/
def printArgOk (R : IProp GF) : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => iprop(⌜ArgWf ii⌝ ∨
      (stringMethodSpecR ii go!"Error" R ∗
        ⌜methodSet ii.ty !! go!"Format" = none ∧ methodSet ii.ty !! go!"Error" = some noArgStringSig⌝) ∨
      (stringMethodSpecR ii go!"String" R ∗
        ⌜methodSet ii.ty !! go!"Format" = none ∧ methodSet ii.ty !! go!"Error" = none ∧
          methodSet ii.ty !! go!"String" = some noArgStringSig ∧
          methodSet ii.ty !! go!"CanInterface" = none⌝))

instance printArgOk_persistent (R : IProp GF) (x : GoInterface) :
    Persistent (printArgOk (GF := GF) R x) := by
  cases x <;> unfold printArgOk <;> infer_instance

/-- An argument `argOk` (the operands of the `printf` family's specs under a method verb) is a
`printArgOk` for any `R`. -/
theorem printArgOk_of_argOk (R : IProp GF) (x : GoInterface) :
    argOk (GF := GF) x ⊢ printArgOk R x := by
  cases x with
  | nil => unfold printArgOk; iintro -; itrivial
  | ok ii =>
    unfold argOk printArgOk
    iintro (%h | ⟨#H, %h⟩ | ⟨#H, %h⟩)
    · ileft; ipureintro; exact h
    · iright; ileft
      isplitl
      · iapply stringMethodSpecR_of_stringMethodSpec $$ H
      · ipureintro; exact h
    · iright; iright
      isplitl
      · iapply stringMethodSpecR_of_stringMethodSpec $$ H
      · ipureintro; exact h

/-- Operands that are all `nil` or `ArgWf` (`ArgsWf`) are `printArgOk R` for any `R`: Go calls no
method of them. -/
theorem printArgsOk_of_argsWf (R : IProp GF) {xs : List GoInterface} (h : ArgsWf xs) :
    ⊢ [∗list] x ∈ xs, printArgOk (GF := GF) R x := by
  induction xs with
  | nil => iapply BigSepL.bigSepL_nil.2; iempintro
  | cons x xs ih =>
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · cases x with
      | nil => unfold printArgOk; itrivial
      | ok ii =>
        unfold printArgOk
        ileft; ipureintro
        exact h ii (by simp)
    · iapply (ih (fun ii hii => h ii (by simp [hii])))

/-- **A `*T` whose `String()` needs `R`** (`R` lent and given back), where `T`'s pointer method set
`ms` (goose's `MethodSetIs`, an instance of the package's `TypeAssumptions`) has `String() string`
and no `Format`, `Error` or `CanInterface`: a `printArgOk R`. The method-set facts are decided by
`decide` (the lookups) and `simp [go.methodSetLookup, fmt.noArgStringSig]` (the signature). -/
theorem printArgOk_stringer {t : go.GoType} {ms : List (GoString × Option go.signature)}
    [go.MethodSetIs t ms] (v : val) (R : IProp GF)
    (hF : go.methodSetLookup ms go!"Format" = none)
    (hE : go.methodSetLookup ms go!"Error" = none)
    (hS : go.methodSetLookup ms go!"String" = some (some noArgStringSig))
    (hR : go.methodSetLookup ms go!"CanInterface" = none) :
    (□ ∀ Φ : val → IProp GF, R -∗ ▷ (∀ s : GoString, R -∗ Φ #s) -∗
        WP (App (Val #(methods t go!"String" v)) (Val #())) {{ Φ }}) ⊢
      printArgOk R (interface.ok (interface.mk t v)) := by
  have h1 := go.MethodSetIs.method_set_is (t := t) go!"Format"
  have h2 := go.MethodSetIs.method_set_is (t := t) go!"Error"
  have h3 := go.MethodSetIs.method_set_is (t := t) go!"String"
  have h4 := go.MethodSetIs.method_set_is (t := t) go!"CanInterface"
  rw [hF] at h1; rw [hE] at h2; rw [hS] at h3; rw [hR] at h4
  iintro #H
  unfold interface.mk printArgOk
  iright; iright
  isplitl
  · unfold stringMethodSpecR
    iexact H
  · ipureintro; exact ⟨h1, h2, h3, h4⟩

/-- **A `*bytes.Buffer`** at `l` holding the unread bytes `bs` is a `printArgOk` operand with
`R := bytes.ownBuffer l bs` (its `String()`, by `bytes.Buffer.String.spec`; Go's `%v` of it calls
`String()`, its pointer method set having no `Format`, `Error` or `CanInterface`). -/
theorem printArgOk_bytesBuffer [bytes.Assumptions]
    (wp_String : bytes.Buffer.String.spec (GF := GF) (hG := hG)) (l : Loc) (bs : List w8) :
    ⊢ printArgOk (GF := GF) (bytes.ownBuffer l bs)
        (interface.ok (interface.mk (go.GoType.PointerType bytes.Buffer.ty) #l)) := by
  iapply printArgOk_stringer (t := go.GoType.PointerType bytes.Buffer.ty) #l _
    (by simp [go.methodSetLookup]) (by simp [go.methodSetLookup])
    (by simp [go.methodSetLookup, noArgStringSig]) (by simp [go.methodSetLookup])
  imodintro
  iintro %Φ HR HΦ
  wp_apply wp_String l bs $$ HR as HR
  iapply HΦ $$ HR

/-- The helper `fmt.callError` with the method's spec needing `R`. -/
theorem wp_callErrorR (ii : GoInterfaceOk) (R : IProp GF) :
    {{ stringMethodSpecR (GF := GF) ii go!"Error" R ∗ R }}
      (App (Val (@! callError)) (Val #(interface.ok ii)))
    {{ RET #(); R }} := by
  wp_start as ⟨#HE, HR⟩
  try wp_auto
  wp_apply wp_with_defer_recover
  iintro %defer %pnc Hdefer Hpnc
  wp_auto
  iunfold stringMethodSpecR at HE
  wp_bind (App (Val #(methods ii.ty go!"Error" ii.v)) (Val #()))
  iapply HE $$ HR
  inext
  iintro %_ HR
  wp_auto
  wp_apply wp_recoverPanic $$ [$Hpnc] as Hpnc
  iapply HΦ
  iexact HR

/-- The helper `fmt.callString` with the method's spec needing `R`. -/
theorem wp_callStringR (ii : GoInterfaceOk) (R : IProp GF) :
    {{ stringMethodSpecR (GF := GF) ii go!"String" R ∗ R }}
      (App (Val (@! callString)) (Val #(interface.ok ii)))
    {{ RET #(); R }} := by
  wp_start as ⟨#HS, HR⟩
  try wp_auto
  wp_apply wp_with_defer_recover
  iintro %defer %pnc Hdefer Hpnc
  wp_auto
  iunfold stringMethodSpecR at HS
  wp_bind (App (Val #(methods ii.ty go!"String" ii.v)) (Val #()))
  iapply HS $$ HR
  inext
  iintro %_ HR
  wp_auto
  wp_apply wp_recoverPanic $$ [$Hpnc] as Hpnc
  iapply HΦ
  iexact HR

set_option maxHeartbeats 4000000 in
/-- The helper `fmt.visitArg` under `%v` (Go's `printArg(arg, 'v')`, as `Fprint` calls it): for a
`printArgOk R` operand, calls what Go calls of it (its `Error()` or `String()`, with `R`, or
nothing), and returns `R`. -/
theorem wp_visitArg_print (x : GoInterface) (R : IProp GF) :
    {{ printArgOk (GF := GF) R x ∗ R }}
      (App (App (App (App (Val (@! visitArg)) (Val #x)) (Val #(W8 118))) (Val #false)) (Val #false))
    {{ RET #(); R }} := by
  cases x with
  | nil =>
    iintro %Φ ⟨-, HR⟩ HΦ
    wp_apply (wp_visitArg_argOk (GF := GF) .nil (W8 118) false false (by simp)) $$ []
    · unfold argOkAt; itrivial
    iapply HΦ $$ HR
  | ok ii =>
    iintro %Φ ⟨Hx, HR⟩ HΦ
    unfold printArgOk
    icases Hx with (%Hwf | ⟨#HE, %hE⟩ | ⟨#HS, %hS⟩)
    · wp_apply (wp_visitArg_argOk (GF := GF) (.ok ii) (W8 118) false false (by simp)) $$ []
      · unfold argOkAt; ileft; ipureintro; exact Hwf
      iapply HΦ $$ HR
    · wp_func_call
      wp_call
      try wp_auto
      wp_apply wp_isBasic as %b %Hb
      obtain ⟨hF, hE⟩ := hE
      have hnB := ne_SliceType_of_method go.byte hE
      have hnS := ne_SliceType_of_method go.string hE
      cases b
      case true =>
        wp_auto
        iapply HΦ
        iexact HR
      wp_auto
      repeat' (first | (wp_apply (wp_callErrorR ii R) $$ [$HE $HR] as HR) | wp_if_destruct | wp_auto |
        simp only [tsc_method1, hF, hE,
        hnB, hnS, ↓reduceIte, noArgStringSig, reduceCtorEq, decide_false, _root_.decide_true])
      all_goals first
        | (iapply HΦ; iexact HR)
        | (exfalso; simp_all; done)
    · wp_func_call
      wp_call
      try wp_auto
      wp_apply wp_isBasic as %b %Hb
      obtain ⟨hF, hE, hS, hR⟩ := hS
      have hnB := ne_SliceType_of_method go.byte hS
      have hnS := ne_SliceType_of_method go.string hS
      cases b
      case true =>
        wp_auto
        iapply HΦ
        iexact HR
      wp_auto
      repeat' (first | (wp_apply (wp_callStringR ii R) $$ [$HS $HR] as HR) | wp_if_destruct | wp_auto |
        simp only [tsc_method1, hF, hE, hS,
        hR, hnB, hnS, ↓reduceIte, noArgStringSig, reduceCtorEq, decide_false, _root_.decide_true])
      all_goals first
        | (iapply HΦ; iexact HR)
        | (exfalso; simp_all; done)

/-- An inert operand `printArgOk` is well formed: it has no method for Go to call. -/
theorem argWf_of_printArgOk_inert (R : IProp GF) (ii : GoInterfaceOk) (hi : InertTy ii.ty) :
    printArgOk (GF := GF) R (.ok ii) ⊢ ⌜ArgWf ii⌝ := by
  unfold printArgOk
  iintro (%Hwf | ⟨-, %hE⟩ | ⟨-, %hS⟩)
  · ipureintro; exact Hwf
  · exfalso; exact inertTy_no_sig hi (.inl rfl) hE.2
  · exfalso; exact inertTy_no_sig hi (.inr rfl) hS.2.2.1

/-- The helper `fmt.printOperand` (Go's `printArg(x, 'v')` on a printer without flags): appends to
the buffer what a bare `%v` prints of `x` (`SprintfOut`: exact for an integer or a string, any
string otherwise), after the call Go makes of `x`'s method, with `R`. -/
theorem wp_printOperand
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG))
    (wp_writeString : fmt.buffer.writeString.spec (GF := GF) (hG := hG))
    (b : Loc) (bs : GoString) (x : GoInterface) (R : IProp GF) :
    {{ bufferOwn (GF := GF) b bs ∗ printArgOk R x ∗ R }}
      (App (App (Val (@! printOperand)) (Val #b)) (Val #x))
    {{ RET #(); ∃ o : GoString, ⌜SprintfOut go!"%v" [x] o⌝ ∗ bufferOwn b (bs ++ o) ∗ R }} := by
  wp_start as ⟨Hb, #Hok, HR⟩
  wp_auto
  wp_apply wp_inert as %bi %Hbi
  wp_if_destruct
  · have hns : ¬ SimpleDirective go!"v" [x] := by
      have hni : ¬ (x = interface.nil ∨ ∃ ii, x = interface.ok ii ∧ InertTy ii.ty) := by
        intro h; have := Hbi.2 h; simp_all
      rintro (h | ⟨-, ii, rest, h, ht⟩ | ⟨-, ii, rest, h, ht⟩ | ⟨-, ii, rest, h, ht⟩)
      · exact absurd h (by decide)
      · cases h; exact hni (.inr ⟨ii, rfl, inertTy_of_isStrArgType ht⟩)
      · cases h; exact hni (.inr ⟨ii, rfl, inertTy_of_isIntArgType ht⟩)
      · cases h; exact hni (.inr ⟨ii, rfl, inertTy_of_isIntArgType ht⟩)
    wp_apply (wp_writeArbitrary wp_Choose wp_ChooseUint64 wp_writeString b bs) $$ Hb as ⟨%r, Hb⟩
    wp_apply (wp_visitArg_print x R) $$ [HR] as HR
    · iframe #; iframe
    wp_apply (wp_writeArbitrary wp_Choose wp_ChooseUint64 wp_writeString b (bs ++ r)) $$ Hb
      as ⟨%r', Hb⟩
    try wp_auto
    iapply HΦ
    iexists (r ++ r')
    simp only [List.append_assoc]
    iframe
    ipureintro; exact .other _ _ _ hns
  · ihave %HxWf : ⌜∀ ii, x = interface.ok ii → ArgWf ii⌝ $$ []
    · cases x with
      | nil => ipureintro; intro ii h; cases h
      | ok ii =>
        have hi : InertTy ii.ty := by
          rcases Hbi.1 rfl with h | ⟨ii', h, hi⟩
          · cases h
          · cases h; exact hi
        ihave %hwf := argWf_of_printArgOk_inert R ii hi $$ Hok
        ipureintro; intro ii' h; cases h; exact hwf
    wp_apply wp_formatArg (fun _ => none) go!"%v" (W64 0) x ⟨by decide, by decide⟩
      (fun _ => HxWf) as %s %next %ok ⟨%Hf1, %Hf2⟩
    wp_if_destruct
    · have hns : ¬ SimpleDirective go!"v" [x] := Hf2 rfl (by decide) []
      wp_apply (wp_writeArbitrary wp_Choose wp_ChooseUint64 wp_writeString b bs) $$ Hb as ⟨%r, Hb⟩
      wp_apply (wp_visitArg_print x R) $$ [HR] as HR
      · iframe #; iframe
      wp_apply (wp_writeArbitrary wp_Choose wp_ChooseUint64 wp_writeString b (bs ++ r)) $$ Hb
        as ⟨%r', Hb⟩
      try wp_auto
      iapply HΦ
      iexists (r ++ r')
      simp only [List.append_assoc]
      iframe
      ipureintro; exact .other _ _ _ hns
    · obtain ⟨h1, h2, h3, -⟩ := Hf1 rfl
      have hn : sint.nat next = 2 := by
        have : (go!"%v" : GoString).length = 2 := rfl
        word
      have hout : SprintfOut go!"%v" [x] s := by
        have h := h3 [] [] (by rw [hn]; exact .done)
        rw [List.append_nil] at h
        exact h.toSprintfOut
      wp_apply wp_writeString $$ Hb as Hb
      try wp_auto
      iapply HΦ
      iexists s
      iframe
      ipureintro; exact hout

end wps

end fmt

end Perennial
