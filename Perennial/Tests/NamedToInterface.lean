/-
`any(x)` for `x` of a named non-interface type `N` (underlying `U`) has dynamic type `N`
(`InterfaceSemantics.convert_to_interface`). The same rule at `U`, if it were an
`under`-tagged step, would be lifted to `N` by `CoreSemantics.convert_underlying` with dynamic
type `U`, and the step being deterministic would give `N = U`. A tag directs instance search
only (anyone may tag a step, as the proof below does), so consistency here comes from
`convert_underlying` not lifting conversions to an interface type (`[NotInterface to_under]`),
not from the tag. The proof of `False` below, at `channel.Channel T` (whose `Assumptions` are part of
`go.Semantics`), must fail, and so must the lifting itself, even from a tagged step taken as a
hypothesis: `fail_if_success` errors if either goes through.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

-- the tactics after the step that must fail never run
set_option linter.unreachableTactic false

namespace Perennial
open github_com.mit_pdos.perennial.goose.model

section
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

example [go.CoreSemantics] [go.InterfaceSemantics] [channel.Assumptions]
    (T : go.GoType) (v : val) : True := by
  fail_if_success
    suffices False from this.elim
    haveI : go.NotNamed (channel.Channel.underlying T) := ⟨trivial⟩
    haveI hu : channel.Channel.underlying T ↓u channel.Channel.underlying T :=
      go.CoreSemantics.underlying_not_named
    haveI hC : channel.Channel.ty T ↓u channel.Channel.underlying T :=
      ⟨(channel.Assumptions.Channel_instance.underlying T).underlying_unfold.trans hu.is_underlying⟩
    haveI : go.NotNamed go.any := ⟨trivial⟩
    haveI : go.any ≤u go.InterfaceType [] := ⟨rfl⟩
    -- the rule at the named type: `mkOk (Channel T) v`
    have h1 := go.InterfaceSemantics.convert_to_interface (v := v)
      (from_ := channel.Channel.ty T) (to := go.any) (elems := [])
    -- the rule at the underlying struct type, re-tagged, then lifted: `mkOk (struct{...}) v`
    have h2u := go.InterfaceSemantics.convert_to_interface (v := v)
      (from_ := channel.Channel.underlying T) (to := go.any) (elems := [])
    haveI h2t := (⟨h2u⟩ : go.IsGoStepPureDetTagged Tag.under _ _ _)
    have h2 := go.CoreSemantics.convert_underlying (from_ := channel.Channel.ty T) (to := go.any) v _
    have heq := h1.isGoStep_pure_det.symm.trans h2.isGoStep_pure_det
    have he := (congrFun heq _).mpr rfl
    simp [go.isInterfaceType, go.isUntypedNil, channel.Channel.underlying] at he
    have hi := go.intoVal_inj he
    simp [interface.mkOk, channel.Channel.ty] at hi
  trivial

-- no lifting to an interface type, even of a tagged step
example [go.CoreSemantics] (N U I : go.GoType) (elems : List go.InterfaceElem) [N ↓u U]
    [I ↓u go.InterfaceType elems] (v : val) (e : Expr)
    [⟦Convert U (go.InterfaceType elems), v⟧ ⤳[under] e] : True := by
  fail_if_success
    have := go.CoreSemantics.convert_underlying (from_ := N) (to := I) v e
  trivial
end

end Perennial
