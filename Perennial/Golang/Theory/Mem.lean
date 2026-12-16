/-
Atomic WPs on typed points-to, the
`Access`/`AccessStrict` classes for accessing (struct field) points-to facts,
and the typed memory tactics `wp_load`, `wp_store`, `wp_alloc`,
`wp_alloc_auto`.

`Access`/`AccessStrict` are iris-lean `ipm_class`es, searched with the proof
mode's typeclass search (which can instantiate metavariables). The last two
parameters are `outParam`s.
-/
module

public import Perennial.Golang.Theory.PostLifting
public meta import Perennial.Golang.Theory.ProofMode
public meta import Perennial.Golang.Theory.PostLifting

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section goose_lang
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

/-- Atomic operations on a typed points-to. -/
class AtomicWps (V : Type) [TypedPointsto (GF := GF) V] [ZeroVal V] : Prop where
  wp_cmpxchg_fail : ∀ (l : Loc) (v' v1 v2 : V) (dq : DFrac) (s : Stuckness) (E : CoPset),
    v' ≠ v1 →
    {{ ▷ (l ↦{dq} v' : IProp GF) }} (CmpXchg (Val #l) (Val #v1) (Val #v2)) @ s; E
    {{ RET (PairV #v' #false); l ↦{dq} v' }}
  wp_cmpxchg_suc : ∀ (l : Loc) (v' v1 v2 : V) (s : Stuckness) (E : CoPset),
    v' = v1 →
    {{ ▷ (l ↦ v' : IProp GF) }} (CmpXchg (Val #l) (Val #v1) (Val #v2)) @ s; E
    {{ RET (PairV #v' #true); l ↦ v2 }}
  wp_atomic_load : ∀ (s : Stuckness) (E : CoPset) (l : Loc) (dq : DFrac) (v : V),
    {{ ▷ (l ↦{dq} v : IProp GF) }} (Load (Val #l)) @ s; E {{ RET #v; l ↦{dq} v }}
  wp_atomic_swap : ∀ (s : Stuckness) (E : CoPset) (l : Loc) (v v' : V),
    {{ (l ↦ v : IProp GF) }} (AtomicSwap (Val #l) (Val #v')) @ s; E {{ RET #v; l ↦ v' }}

export AtomicWps (wp_cmpxchg_fail wp_cmpxchg_suc wp_atomic_load wp_atomic_swap)

/-- Prove `AtomicWps V` for a type whose typed points-to is
`heapPointsto l dq #v`. -/
macro "solve_atomic_wps" : tactic => `(tactic| (
  constructor
  all_goals try simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_heap]
  · intro l v' v1 v2 dq s E Hne
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hl, >%Hnn⟩
    iapply Perennial.wp_cmpxchg_fail l dq #v' #v1 #v2 (fun h => Hne (go.intoVal_inj h)) $$ Hl
    inext; iintro Hl
    iapply HΦ; iframe Hl; ipureintro; exact Hnn
  · intro l v' v1 v2 s E Heq
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hl, >%Hnn⟩
    iapply Perennial.wp_cmpxchg_suc l #v1 #v2 #v' (congrArg _ Heq) $$ Hl
    inext; iintro Hl
    iapply HΦ; iframe Hl; ipureintro; exact Hnn
  · intro s E l dq v
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hl, >%Hnn⟩
    iapply Perennial.wp_load l dq #v $$ Hl
    inext; iintro Hl
    iapply HΦ; iframe Hl; ipureintro; exact Hnn
  · intro s E l v v'
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hl, %Hnn⟩
    iapply Perennial.wp_atomic_swap l #v #v' $$ Hl
    inext; iintro Hl
    iapply HΦ; iframe Hl; ipureintro; exact Hnn))

instance atomic_wps_uint8 : AtomicWps (GF := GF) w8 := by solve_atomic_wps
instance atomic_wps_bool : AtomicWps (GF := GF) Bool := by solve_atomic_wps
instance atomic_wps_loc : AtomicWps (GF := GF) Loc := by solve_atomic_wps

/-- The byte atomics of width `w` on the typed points-to of an integer of `w` bytes. -/
class ByteAtomicWps (V : Type) [TypedPointsto (GF := GF) V] [Add V] (w : outParam Nat) :
    Prop where
  wp_load_bytes_typed : ∀ (s : Stuckness) (E : CoPset) (l : Loc) (dq : DFrac) (v : V),
    {{ ▷ (l ↦{dq} v : IProp GF) }} (LoadBytes w (Val #l)) @ s; E {{ RET #v; l ↦{dq} v }}
  wp_swap_bytes_typed : ∀ (s : Stuckness) (E : CoPset) (l : Loc) (v v' : V),
    {{ ▷ (l ↦ v : IProp GF) }} (SwapBytes w (Val #l) (Val #v')) @ s; E {{ RET #v; l ↦ v' }}
  wp_add_bytes_typed : ∀ (s : Stuckness) (E : CoPset) (l : Loc) (v d : V),
    {{ ▷ (l ↦ v : IProp GF) }} (AddBytes w (Val #l) (Val #d)) @ s; E
    {{ RET #(v + d); l ↦ (v + d) }}
  wp_cmpxchg_bytes_fail_typed : ∀ (l : Loc) (v' v1 v2 : V) (dq : DFrac) (s : Stuckness)
      (E : CoPset), v' ≠ v1 →
    {{ ▷ (l ↦{dq} v' : IProp GF) }} (CmpXchgBytes w (Val #l) (Val (PairV #v1 #v2))) @ s; E
    {{ RET (PairV #v' #false); l ↦{dq} v' }}
  wp_cmpxchg_bytes_suc_typed : ∀ (l : Loc) (v' v1 v2 : V) (s : Stuckness) (E : CoPset),
    v' = v1 →
    {{ ▷ (l ↦ v' : IProp GF) }} (CmpXchgBytes w (Val #l) (Val (PairV #v1 #v2))) @ s; E
    {{ RET (PairV #v' #true); l ↦ v2 }}

export ByteAtomicWps (wp_load_bytes_typed wp_swap_bytes_typed wp_add_bytes_typed
  wp_cmpxchg_bytes_fail_typed wp_cmpxchg_bytes_suc_typed)

/-- Prove `ByteAtomicWps V w` for an integer type `V` of `w` bytes, whose typed points-to is
its bytes. -/
macro "solve_byte_atomic_wps" : tactic => `(tactic| (
  constructor
  all_goals try simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_w64,
    typedPointstoDef_w32]
  · intro s E l dq v
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hbs, >%Hnn⟩
    iapply wp_load_bytes _ l dq _ #v (bytesVal_valBytes (by rw [go.intoVal_unfold]; rfl)) $$ Hbs
    inext; iintro Hbs
    iapply HΦ; iframe Hbs; ipureintro; assumption
  · intro s E l v v'
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hbs, >%Hnn⟩
    iapply wp_swap_bytes _ l _ _ #v #v' (bytesVal_valBytes (by rw [go.intoVal_unfold]; rfl))
      (by rw [go.intoVal_unfold]; rfl) $$ Hbs
    inext; iintro Hbs
    iapply HΦ; iframe Hbs; ipureintro; assumption
  · intro s E l v d
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hbs, >%Hnn⟩
    iapply wp_add_bytes _ l _ _ #v #d #(v + d) (bytesVal_valBytes (by rw [go.intoVal_unfold]; rfl))
      (by simp only [go.intoVal_unfold, atomicAddEval]) (by rw [go.intoVal_unfold]; rfl) $$ Hbs
    inext; iintro Hbs
    iapply HΦ; iframe Hbs; ipureintro; assumption
  · intro l v' v1 v2 dq s E Hne
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hbs, >%Hnn⟩
    iapply wp_cmpxchg_bytes_fail _ l dq _ #v' #v1 #v2
      (bytesVal_valBytes (by rw [go.intoVal_unfold]; rfl)) (fun h => Hne (go.intoVal_inj h))
      $$ Hbs
    inext; iintro Hbs
    iapply HΦ; iframe Hbs; ipureintro; assumption
  · intro l v' v1 v2 s E Heq
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hbs, >%Hnn⟩
    iapply wp_cmpxchg_bytes_suc _ l _ _ #v' #v1 #v2
      (bytesVal_valBytes (by rw [go.intoVal_unfold]; rfl)) (congrArg _ Heq)
      (by rw [go.intoVal_unfold]; rfl) $$ Hbs
    inext; iintro Hbs
    iapply HΦ; iframe Hbs; ipureintro; assumption))

instance byte_atomic_wps_w64 : ByteAtomicWps (GF := GF) w64 8 := by solve_byte_atomic_wps
instance byte_atomic_wps_w32 : ByteAtomicWps (GF := GF) w32 4 := by solve_byte_atomic_wps

end goose_lang

/-! ## Access to (sub-)points-to facts -/

/-- `AccessStrict A A' P P'`: from `P` one can take out `A`, and putting back
`A'` gives `P'` (e.g. a struct field points-to from a struct points-to). -/
@[ipm_class]
class AccessStrict {PROP : Type _} [BI PROP] (A A' : PROP) (P P' : outParam PROP) : Prop where
  access_strict : P ⊢ A ∗ (A' -∗ P')

/-- The reflexive-transitive closure of `AccessStrict`. -/
@[ipm_class]
class Access {PROP : Type _} [BI PROP] (A A' P : PROP) (P' : outParam PROP) : Prop where
  access : P ⊢ A ∗ (A' -∗ P')

export AccessStrict (access_strict)
export Access (access)

@[ipm_backtrack]
instance access_transitive {PROP : Type _} [BI PROP] {Q P P' Q' A A' : PROP}
    [h1 : AccessStrict A A' P P'] [h2 : Access P P' Q Q'] : Access A A' Q Q' where
  access := by
    iintro H
    icases h2.access $$ H with ⟨H, Hwand⟩
    icases h1.access_strict $$ H with ⟨H, Hwand'⟩
    iframe H
    iintro H
    iapply Hwand
    iapply Hwand' $$ H

instance access_trivial {PROP : Type _} [BI PROP] (P P' : PROP) : Access P P' P P' where
  access := by iintro H; iframe H; iintro H; iexact H

/-! ## Tactic lemmas -/

section tac_lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

theorem access_split {Δ Δ' P A : IProp GF} {p : Bool} [h : Access A A P P]
    (hsplit : Δ ⊣⊢ Δ' ∗ iprop(□?p P)) : Δ ⊢ A ∗ (A -∗ Δ) := by
  cases p
  · have hsplit : Δ ⊣⊢ Δ' ∗ P := hsplit
    iintro HΔ
    icases hsplit.1 $$ HΔ with ⟨HΔ', HP⟩
    icases h.access $$ HP with ⟨HA, Hclose⟩
    iframe HA
    iintro HA
    iapply hsplit.2
    iframe HΔ'
    iapply Hclose $$ HA
  · have hsplit : Δ ⊣⊢ Δ' ∗ iprop(□ P) := hsplit
    iintro HΔ
    icases hsplit.1 $$ HΔ with ⟨HΔ', #HP⟩
    icases h.access $$ HP with ⟨HA, -⟩
    iframe HA
    iintro -
    iapply hsplit.2
    iframe HΔ' HP

theorem tac_wp_load {V : Type} {t : go.GoType} [ZeroVal V] [tpt : TypedPointsto (GF := GF) V]
    [IntoValTyped (GF := GF) V t] {K : List EctxItem} {l : Loc} {v : V} {dq : DFrac}
    {Δ Δ' P : IProp GF} {p : Bool} {s : Stuckness} {E : CoPset} {Φ : val → IProp GF}
    [hacc : Access (l ↦{dq} v) (l ↦{dq} v) P P]
    (hsplit : Δ ⊣⊢ Δ' ∗ iprop(□?p P)) (h : Δ ⊢ WP (fill K (Val #v)) @ s; E {{ Φ }}) :
    Δ ⊢ WP (fill K (App (Val (GoInstruction (GoLoad t))) (Val #l))) @ s; E {{ Φ }} := by
  refine .trans ?_ (wp_bind (fill K))
  refine (access_split (h := hacc) hsplit).trans ?_
  iintro ⟨HA, Hclose⟩
  iapply IntoValTyped.wp_load (t := t) l dq v $$ HA
  inext
  iintro HA
  iapply h
  iapply Hclose $$ HA

theorem tac_wp_store {V : Type} {t : go.GoType} [ZeroVal V] [tpt : TypedPointsto (GF := GF) V]
    [IntoValTyped (GF := GF) V t] {K : List EctxItem} {l : Loc} {v w : V}
    {Δ Δ' Δ'' P P' : IProp GF} {s : Stuckness} {E : CoPset} {Φ : val → IProp GF}
    [hacc : Access (l ↦ v) (l ↦ w) P P']
    (hsplit : Δ ⊣⊢ Δ' ∗ P) (hadd : Δ' ∗ P' ⊣⊢ Δ'')
    (h : Δ'' ⊢ WP (fill K (Val #())) @ s; E {{ Φ }}) :
    Δ ⊢ WP (fill K (App (Val (GoInstruction (GoStore t))) (Val (PairV #l #w)))) @ s; E {{ Φ }} := by
  refine .trans ?_ (wp_bind (fill K))
  refine hsplit.1.trans ?_
  iintro ⟨HΔ', HP⟩
  icases hacc.access $$ HP with ⟨HA, Hclose⟩
  iapply IntoValTyped.wp_store (t := t) l v w $$ HA
  inext
  iintro HA
  iapply h
  iapply hadd.1
  iframe HΔ'
  iapply Hclose $$ HA

theorem tac_wp_alloc {V : Type} {t : go.GoType} [ZeroVal V] [tpt : TypedPointsto (GF := GF) V]
    [IntoValTyped (GF := GF) V t] {K : List EctxItem} {v : V}
    {Δ : IProp GF} {s : Stuckness} {E : CoPset} {Φ : val → IProp GF}
    (h : ∀ l : Loc, Δ ∗ (l ↦ v) ⊢ WP (fill K (Val #l)) @ s; E {{ Φ }}) :
    Δ ⊢ WP (fill K (App (Val (GoInstruction (GoAlloc t))) (Val #v))) @ s; E {{ Φ }} := by
  refine .trans ?_ (wp_bind (fill K))
  iintro HΔ
  iapply IntoValTyped.wp_alloc (t := t) v
  · itrivial
  inext
  iintro %l Hl
  iapply h l
  iframe

end tac_lemmas

section func_lit
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] [go.PreSemantics]

/-- A function literal value is the Go function value `#(func.mk f x e)` (used
by `wp_store` to store function literals). -/
theorem recv_eq_func_mk (f x : Binder) (e : Expr) : (RecV f x e : val) = #(func.mk f x e) := by
  rw [go.intoVal_unfold GoFunc]

end func_lit

/-! ## The memory tactics -/

section tactics
open Lean Elab Tactic Meta Qq Iris.ProofMode

/-- If `e` is `#x` (`intoVal x`), return `(V, x)`. -/
meta def isIntoVal? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if e.isAppOfArity ``GoGlobalContext.intoVal 4 then
    return some (e.getArg! 2, e.getArg! 3)
  return none

/-- If `e` is `Val (GoInstruction i)` applied to `arg` with `i` satisfying
`instr`, return `(i, arg)`. -/
meta def isGoInstrApp? (e : Lean.Expr) (instr : Name) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e ← whnfR (← instantiateMVars e)
  let_expr Perennial.Expr.App _ f arg := e | return none
  let some fv ← isGooseVal? f | return none
  let fv ← whnfR fv
  let_expr Perennial.val.GoInstruction _ i := fv | return none
  let i ← whnfR i
  unless i.isAppOf instr do return none
  let some argv ← isGooseVal? arg | return none
  return some (i, argv)

-- `hypsList` (all hypotheses of an Iris context) is in `PostLifting.lean`.

/-- The hypotheses of `hyps` (as `hypsList`), with those that are a typed
points-to at exactly the address `l` first: these are tried first by
`wp_load`/`wp_store`, so that the common case needs a single `Access` search
instead of one per hypothesis. -/
meta def hypsListFor {u} {prop : Q(Type u)} {bi : Q(BI $prop)} {e} (hyps : Hyps bi e) (l : Lean.Expr) :
    MetaM (List (Name × IVarId × Q(Bool) × Q($prop))) := do
  let mut exact := #[]
  let mut rest := #[]
  for h@(_, _, _, ty) in hypsList hyps do
    let ty ← instantiateMVars ty
    if ty.isAppOfArity ``typedPointsto 6 && ty.getArg! 3 == l then exact := exact.push h
    else rest := rest.push h
  return exact.toList ++ rest.toList

/-- The typed points-to `@typedPointsto GF V inst l v dq`, with fresh
metavariables for `V`, the `TypedPointsto` instance, `v` (unless given) and
`dq` (unless given). -/
meta def mkTypedPointstoMVars (GF l : Lean.Expr) (V? v? dq? : Option Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let V ← match V? with | some V => pure V | none => mkFreshExprMVar (mkSort (mkLevelSucc .zero))
  let instTy ← mkAppOptM ``TypedPointsto #[some GF, some V]
  let inst ← mkFreshExprMVar instTy
  let v ← match v? with | some v => pure v | none => mkFreshExprMVar V
  let dq ← match dq? with | some dq => pure dq | none => mkFreshExprMVar (mkConst ``DFrac)
  let pt ← mkAppOptM ``typedPointsto #[some GF, some V, some inst, some l, some v, some dq]
  return (pt, V, inst, v, dq)

/-- Search for `Access A A' P ?P'` with the proof mode's typeclass search. -/
meta def synthAccess (A A' P : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let P' ← mkFreshExprMVar (← inferType P)
  let ty ← mkAppM ``Access #[A, A', P, P']
  match ← ProofMode.trySynthInstance ty with
  | .some (inst, _) => return some (inst, ← instantiateMVars P')
  | _ => return none

/-- Run `x` with the unifier configuration of the proof mode's typeclass search
(iris-lean's `synthInstanceCore?`), under which it unifies an instance with a goal. -/
meta def withIPMSynthConfig {α} (x : MetaM α) : MetaM α :=
  withConfig (fun c => { c with
    isDefEqStuckEx := false, transparency := .instances,
    foApprox := true, ctxApprox := true, constApprox := false, univApprox := false }) <|
  withOptions (·.set `backward.isDefEq.respectTransparency.instanceSearchTypes false) <|
  withInTypeClassResolution x

/-- A filter on the hypotheses `Ps` that `wp_load`/`wp_store` try one by one with
`synthAccess A A' P`: entry `i` is `false` only if the search for
`Access A A' Ps[i] ?P'` certainly fails, so that the caller may skip it; `none`
if this cannot be decided cheaply (no filtering). `mkA` builds `(A, A')` (with
fresh metavariables); everything it and the filter do is undone.

Why it is exact. The proof mode's search (iris-lean `synthInstanceMainCore`)
tries the instances of `Access` one by one, never backtracking into a solved
subgoal. When those instances are only `access_trivial` and `access_transitive`
(checked here: no other global or local instance, no tactic instance), the search
for `Access X X' P ?P'` first unifies `X` with `P` (`access_trivial`, which is
committed to when it unifies), else solves `AccessStrict X X' ?Y ?Y'`, whose
`?Y`/`?Y'` are output parameters (so it does not depend on `P`), and continues
with `Access ?Y ?Y' P ?P'`. So it can only succeed if `P` unifies (in the search's
configuration) with one of `A = Y₀, Y₁, Y₂, …`, where `Yₖ₊₁` is the solution of
`AccessStrict Yₖ Yₖ' ?Y ?Y'`, each tried in the metavariable context of the search
at that point. The chain is computed once here, by the same search, and each `P`
is unified with its elements: much cheaper than one search per hypothesis, which
repeats the `AccessStrict` search (thousands of struct field instances) every
time. -/
meta def accessFilter (mkA : MetaM (Lean.Expr × Lean.Expr)) (Ps : Array Lean.Expr) :
    MetaM (Option (Array Bool)) := do
  unless goose.wp.accessFilter.get (← getOptions) do return none
  let s0 ← saveState
  try
    let (A, A') ← mkA
    let PROP ← inferType A
    let goalTy ← mkAppM ``Access #[A, A', ← mkFreshExprMVar PROP, ← mkFreshExprMVar PROP]
    let insts ← SynthInstance.getInstances goalTy
    unless insts.all (fun i => i.val.isConstOf ``access_trivial || i.val.isConstOf ``access_transitive) do
      return none
    let tacs ← (Iris.ProofMode.synthTacticExt.getState (← getEnv)).getUnify goalTy
    unless tacs.isEmpty do return none
    -- the chain `Y₀ = A, Y₁, …`, each with the state in which the search unifies it
    let mut chain : Array (Lean.Expr × Meta.SavedState) := #[(A, ← saveState)]
    let mut X := A
    let mut X' := A'
    let mut complete := false
    for _ in [:16] do
      let Y ← mkFreshExprMVar PROP
      let Y' ← mkFreshExprMVar PROP
      match ← ProofMode.trySynthInstance (← mkAppM ``AccessStrict #[X, X', Y, Y']) with
      | .some _ =>
        X ← instantiateMVars Y
        X' ← instantiateMVars Y'
        chain := chain.push (X, ← saveState)
      | _ =>
        complete := true
        break
    unless complete do return none
    let mut res := #[]
    for P in Ps do
      let mut ok := false
      for (Y, s) in chain do
        s.restore
        let P ← instantiateMVars P
        -- (an error, e.g. a deterministic timeout, keeps the hypothesis)
        let unifies ← try withIPMSynthConfig (isDefEq P Y) catch _ => pure true
        if unifies then
          ok := true
          break
      res := res.push ok
    return some res
  catch _ => return none
  finally s0.restore

/-- With `goose.wp.accessFilterCheck`: fail if the `Access A A' P ?P'` search for a
hypothesis `P` that `accessFilter` skipped succeeds. -/
meta def accessFilterCheck (mkA : MetaM (Lean.Expr × Lean.Expr)) (P : Lean.Expr) : MetaM Unit := do
  unless goose.wp.accessFilterCheck.get (← getOptions) do return
  let found ← withoutModifyingState do
    let (A, A') ← mkA
    return (← synthAccess A A' P).isSome
  if found then
    throwError "accessFilter skipped a hypothesis the Access search accepts:{indentExpr P}"

/-- One `wp_load` step: find `![t] #l` in evaluation position and a hypothesis
`P` (spatial or intuitionistic) with `Access (l ↦{dq} v) (l ↦{dq} v) P P`;
the load returns `#v` and keeps the context. Also returns the loaded value `#v`. -/
meta def iWpLoadStepV {u} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (hyps : Hyps bi ehyps) (wp : GooseWpGoal) :
    ProofModeM ((ehyps' : Q($prop)) × Hyps bi ehyps' × Lean.Expr × (Lean.Expr → MetaM Lean.Expr) × Lean.Expr) := do
  let some ((t, l), K, _) ← findEctx wp.e (fun _ e => do
      let some (i, lv) ← isGoInstrApp? e ``GoInstruction.GoLoad | throwError "no"
      let some (_, l) ← isIntoVal? lv | throwError "no"
      return (i.getArg! 1, l))
    | throwIPMError "could not find a load `![t] #l`"
  let GF := (← gooseGSArgs wp.ι)[5]!
  let hs ← hypsListFor hyps l
  let keep? ← accessFilter (do
      let (A, _) ← mkTypedPointstoMVars GF l none none none
      return (A, A)) (hs.toArray.map (·.2.2.2))
  for ((_, ivar, p, P), i) in hs.zipIdx do
    if let some keep := keep? then
      unless keep[i]! do
        accessFilterCheck (do
          let (A, _) ← mkTypedPointstoMVars GF l none none none
          return (A, A)) P
        continue
    let saved ← saveState
    let (A, V, inst, v, dq) ← mkTypedPointstoMVars GF l none none none
    if let some (hacc, P') ← synthAccess A A P then
      if ← isDefEq P' P then
        let r := hyps.remove true ivar
        let v ← instantiateMVars v
        let vv ← instantiateMVars (← mkAppOptM ``GoGlobalContext.intoVal
          #[none, none, some (← instantiateMVars V), some v])
        let filled ← fillExpr K (mkApp2 (mkConst ``Perennial.Expr.Val) wp.ext vv)
        let k := fun (h : Lean.Expr) => do
          let V ← instantiateMVars V
          let inst ← instantiateMVars inst
          wp.mkAppNamed ``tac_wp_load
            [("Δ", ehyps), ("Δ'", r.e'), ("Φ", wp.Φ),
             ("V", V), ("t", t), ("K", wp.quoteK K), ("l", l), ("v", v),
             ("dq", ← instantiateMVars dq), ("p", r.p), ("P", P),
             ("s", wp.s), ("E", wp.E), ("tpt", inst), ("hacc", hacc),
             ("hsplit", r.pf), ("!h", h)]
        let _ := p
        return ⟨ehyps, hyps, filled, k, vv⟩
    restoreState saved
  throwIPMError "could not find a points-to in context covering the address {l}"

/-- `iWpLoadStepV` without the loaded value. -/
meta def iWpLoadStep {u} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (hyps : Hyps bi ehyps) (wp : GooseWpGoal) :
    ProofModeM ((ehyps' : Q($prop)) × Hyps bi ehyps' × Lean.Expr × (Lean.Expr → MetaM Lean.Expr)) := do
  let ⟨_, hyps', e', k, _⟩ ← iWpLoadStepV hyps wp
  return ⟨_, hyps', e', k⟩

/-- One `wp_store` step: find `GoStore t (#l, #w)` and a spatial hypothesis
`P` with `Access (l ↦ v) (l ↦ w) P P'`; `P` is replaced by `P'` (same name). -/
meta def iWpStoreStep {u} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (hyps : Hyps bi ehyps) (wp : GooseWpGoal) :
    ProofModeM ((ehyps' : Q($prop)) × Hyps bi ehyps' × Lean.Expr × (Lean.Expr → MetaM Lean.Expr)) := do
  let some ((t, l, W, w), K, _) ← findEctx wp.e (fun _ e => do
      let some (i, arg) ← isGoInstrApp? e ``GoInstruction.GoStore | throwError "no"
      let arg ← whnfR arg
      let_expr Perennial.val.PairV _ lv wv := arg | throwError "no"
      let some (_, l) ← isIntoVal? lv | throwError "no"
      let some (W, w) ← isIntoVal? wv | throwError "no"
      return (i.getArg! 1, l, W, w))
    | throwIPMError "could not find a store `GoStore t (#l, #w)`"
  let GF := (← gooseGSArgs wp.ι)[5]!
  -- (instantiated: an assigned instance metavariable in the context would make every
  -- later `instantiateMVars` of the context traverse it)
  let own1 ← instantiateMVars (← mkAppM ``DFrac.own
    #[← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Iris.Qp), some (mkRawNatLit 1), none]])
  let hs ← hypsListFor hyps l
  let keep? ← accessFilter (do
      let (A, _, inst, _, _) ← mkTypedPointstoMVars GF l (some W) none (some own1)
      let A' ← mkAppOptM ``typedPointsto #[some GF, some W, some inst, some l, some w, some own1]
      return (A, A')) (hs.toArray.map (·.2.2.2))
  for ((name, ivar, p, P), i) in hs.zipIdx do
    if isTrue p then continue
    if let some keep := keep? then
      unless keep[i]! do
        accessFilterCheck (do
          let (A, _, inst, _, _) ← mkTypedPointstoMVars GF l (some W) none (some own1)
          let A' ← mkAppOptM ``typedPointsto #[some GF, some W, some inst, some l, some w, some own1]
          return (A, A')) P
        continue
    let saved ← saveState
    let (A, _, inst, v, _) ← mkTypedPointstoMVars GF l (some W) none (some own1)
    let A' ← mkAppOptM ``typedPointsto #[some GF, some W, some inst, some l, some w, some own1]
    if let some (hacc, P') ← synthAccess A A' P then
      let r := hyps.remove true ivar
      let ⟨ehyps'', hyps'', hadd⟩ := r.hyps'.add bi name ivar q(false) P'
      let unitV ← instantiateMVars (← mkAppOptM ``GoGlobalContext.intoVal
        #[none, none, some (mkConst ``Unit), some (mkConst ``Unit.unit)])
      let filled ← fillExpr K (mkApp2 (mkConst ``Perennial.Expr.Val) wp.ext unitV)
      let k := fun (h : Lean.Expr) => do
        wp.mkAppNamed ``tac_wp_store
          [("Δ", ehyps), ("Δ'", r.e'), ("Δ''", ehyps''), ("Φ", wp.Φ),
           ("V", W), ("t", t), ("K", wp.quoteK K), ("l", l), ("v", ← instantiateMVars v),
           ("w", w), ("P", P), ("P'", P'),
           ("s", wp.s), ("E", wp.E), ("tpt", ← instantiateMVars inst),
           ("hacc", hacc), ("hsplit", r.pf), ("hadd", hadd), ("!h", h)]
      return ⟨_, hyps'', filled, k⟩
    restoreState saved
  throwIPMError "could not find a points-to in context covering the address {l}"

/-- If the WP expression stores a function literal, `GoStore t (#l, RecV f x e)`,
rewrite the stored value to the Go function value `#(func.mk f x e)`
(`recv_eq_func_mk`), so that `wp_store` can use the typed points-to at `GoFunc`.
Returns the new (inner) expression and a function turning a proof of the new goal
into a proof of the old one. -/
meta def iWpStoreFuncLit? (wp : GooseWpGoal) (Δ : Lean.Expr) :
    ProofModeM (Option (Lean.Expr × (Lean.Expr → MetaM Lean.Expr))) := do
  let some ((sv, lv, f, x, body), K, _) ← findEctx (α := Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) wp.e
      (fun _ e => do
        let e ← whnfR e
        let_expr Perennial.Expr.App _ fe arg := e | throwError "no"
        let some _ ← isGoInstrApp? e ``GoInstruction.GoStore | throwError "no"
        let some argv ← isGooseVal? arg | throwError "no"
        let argv ← whnfR argv
        let_expr Perennial.val.PairV _ lv wv := argv | throwError "no"
        if (← isIntoVal? wv).isSome then throwError "no"
        let wv ← whnfR wv
        let_expr Perennial.val.RecV _ f x body := wv | throwError "no"
        return (fe, lv, f, x, body))
    | return none
  let _ := sv
  let ext := wp.ext
  let pf ← mkAppM ``recv_eq_func_mk #[f, x, body]
  let valTy := mkApp (mkConst ``Perennial.val) ext
  let motive ← withLocalDeclD `w valTy fun w => do
    let pair := mkApp3 (mkConst ``Perennial.val.PairV) ext lv w
    let inner := mkApp3 (mkConst ``Perennial.Expr.App) ext sv (mkApp2 (mkConst ``Perennial.Expr.Val) ext pair)
    mkLambdaFVars #[w] (wp.wrap (← fillExpr K inner))
  let heq ← mkCongrArg motive pf
  let some (_, _, rhs) := (← instantiateMVars (← inferType heq)).eq? | return none
  let rhs ← instantiateMVars rhs
  let e' := match wp.tail with
    | none => rhs.headBeta
    | some _ => rhs.headBeta.appArg!
  let lhs := (mkApp motive (mkApp4 (mkConst ``Perennial.val.RecV) ext f x body)).headBeta
  return some (e', fun h => wp.mkAppNamed ``tac_wp_expr_simp
    [("Δ", Δ), ("s", wp.s), ("E", wp.E), ("Φ", wp.Φ), ("e", lhs), ("e'", wp.wrap e'),
     ("!h", h), ("!heq", heq)])

/-- A `wp_alloc` step: find `GoAlloc t #v` (optionally only as the argument of
`let: "x" := _ in _`, when `auto`), and continue under a fresh location `l`
with the new hypothesis `l ↦ v`. `names` gives the Lean and Iris names (from
the `let:` binder when `auto`: `x_ptr` and `x`). -/
meta def iWpAllocStep {u} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (hyps : Hyps bi ehyps) (wp : GooseWpGoal) (auto : Bool)
    (names : Option (Name × Name))
    (k : ∀ {ehyps' : Q($prop)}, Hyps bi ehyps' → GooseWpGoal → ProofModeM Lean.Expr) :
    ProofModeM Lean.Expr := do
  let some ((t, V, v, letName?), K, _) ← findEctx wp.e (fun K e => do
      let some (i, vv) ← isGoInstrApp? e ``GoInstruction.GoAlloc | throwError "no"
      let some (V, v) ← isIntoVal? vv | throwError "no"
      -- the `let:` binder name, from the enclosing evaluation context item
      let letName? ← match K with
        | Ki :: _ =>
          let Ki ← whnfR Ki
          if Ki.isAppOfArity ``EctxItem.AppRCtx 2 then
            let f ← whnfR (Ki.getArg! 1)
            match_expr f with
            | Perennial.Expr.Rec _ fb xb _ =>
              let fb ← whnfR fb; let xb ← whnfR xb
              if fb.isAppOf ``Binder.BAnon then
                match_expr xb with
                | Binder.BNamed s =>
                  match (← whnfR s) with
                  | .lit (.strVal s) => pure (some s)
                  | _ => pure none
                | _ => pure none
              else pure none
            | _ => pure none
          else pure none
        | [] => pure none
      if auto && letName?.isNone then throwError "no"
      return (i.getArg! 1, V, v, letName?))
    | throwIPMError "could not find an allocation `GoAlloc t #v`"
  let (lName, hName) := match names, letName? with
    | some ns, _ => ns
    | none, some x => (Name.mkSimple (x ++ "_ptr"), Name.mkSimple x)
    | none, none => (`l, `Hl)
  let GF := (← gooseGSArgs wp.ι)[5]!
  -- (instantiated: an assigned instance metavariable in the context would make every
  -- later `instantiateMVars` of the context traverse it)
  let own1 ← instantiateMVars (← mkAppM ``DFrac.own
    #[← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Iris.Qp), some (mkRawNatLit 1), none]])
  let instTy ← mkAppOptM ``TypedPointsto #[some GF, some V]
  let inst ← synthInstance instTy
  let locTy := mkConst ``Perennial.Loc
  -- the continuation `∀ l, Δ ∗ l ↦ v ⊢ WP K[#l]` is a metavariable, introduced with
  -- `MVarId.intro` (a delayed assignment), so that the (large) continuation proof is
  -- not abstracted over `l` here (that made `wp_auto` quadratic)
  let mkParts (l : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let pt ← instantiateMVars
      (← mkAppOptM ``typedPointsto #[some GF, some V, some inst, some l, some v, some own1])
    let lv ← instantiateMVars
      (← mkAppOptM ``GoGlobalContext.intoVal #[none, none, some locTy, some l])
    let filled ← fillExpr K (mkApp2 (mkConst ``Perennial.Expr.Val) wp.ext lv)
    return (pt, filled)
  let hTy ← withLocalDeclD lName locTy fun l => do
    let (pt, filled) ← mkParts l
    let lhs ← instantiateMVars (← mkAppOptM ``BIBase.sep #[some prop, none, some ehyps, some pt])
    let T ← instantiateMVars
      (← mkAppOptM ``BIBase.Entails #[some prop, none, some lhs, some (wp.mk' filled wp.Φ)])
    mkForallFVars #[l] T
  let m ← mkFreshExprSyntheticOpaqueMVar hTy
  binderSteps.modify (· + 1)
  let (l, m') ← m.mvarId!.intro lName
  m'.withContext do
    let l := mkFVar l
    let (pt, filled) ← mkParts l
    let ivar ← mkFreshIVarId false
    let ⟨ehyps', hyps', hadd⟩ := hyps.add bi hName ivar q(false) pt
    let pfCont ← k hyps' { wp with e := filled }
    -- `hadd : Δ ∗ □?false (l ↦ v) ⊣⊢ Δ'`
    let pfl ← mkAppNamed ``tac_add_hyp
      [("PROP", prop), ("Δ", ehyps), ("Δ'", ehyps'), ("Q", wp.mk' filled wp.Φ), ("P", pt),
       ("hadd", hadd), ("!h", pfCont)]
    m'.assign pfl
  let pf := m
  wp.mkAppNamed ``tac_wp_alloc
    [("Δ", ehyps), ("Φ", wp.Φ), ("V", V), ("t", t), ("K", wp.quoteK K), ("v", v),
     ("s", wp.s), ("E", wp.E), ("tpt", inst), ("!h", pf)]

end tactics

open Lean Elab Tactic Meta Qq Iris.ProofMode in
/-- `wp_load` performs a typed load `![t] #l` in evaluation position, using a
hypothesis covering `l`: either `l ↦{dq} v` itself, or a hypothesis from which
it can be accessed (`Access` instance, e.g. a struct points-to for a field
address). The load produces `#v`. -/
elab "wp_load" : tactic =>
  runTacticGooseWp `wp_load fun mvar g wp => do
    let ⟨_, hyps', e', k⟩ ← iWpLoadStep g.hyps wp
    mvar.assign (← k (← iWpFinish hyps' { wp with e := e' }))

open Lean Elab Tactic Meta Qq Iris.ProofMode in
/-- `wp_store` performs a typed store `GoStore t (#l, #w)` in evaluation
position, using a spatial hypothesis covering `l` with full ownership, which is
updated to the new value. -/
elab "wp_store" : tactic =>
  runTacticGooseWp `wp_store fun mvar g wp => do
    -- a stored function literal `RecV f x e` is first rewritten to `#(func.mk f x e)`
    let (wp, k0) ← match ← iWpStoreFuncLit? wp g.e with
      | some (e', k0) => pure ({ wp with e := e' }, k0)
      | none => pure (wp, pure)
    let ⟨_, hyps', e', k⟩ ← iWpStoreStep g.hyps wp
    mvar.assign (← k0 (← k (← iWpFinish hyps' { wp with e := e' })))

open Lean Elab Tactic Meta Qq Iris.ProofMode in
/-- `wp_alloc l as H` performs an allocation `GoAlloc t #v` in evaluation
position, introducing the location `l` and the hypothesis `H : l ↦ v`. -/
elab "wp_alloc " l:ident " as " H:ident : tactic =>
  runTacticGooseWp `wp_alloc fun mvar g wp => do
    mvar.assign (← iWpAllocStep g.hyps wp false (some (l.getId, H.getId))
      fun hyps' wp' => iWpFinish hyps' wp')

open Lean Elab Tactic Meta Qq Iris.ProofMode in
/-- `wp_alloc_auto` performs an allocation `let: "x" := GoAlloc t #v in e`,
naming the location `x_ptr` and the points-to `x`. If there is no `let:`-bound
allocation, an anonymous allocation (e.g. `&S{..}`) is performed, with
inaccessible names. (`wp_auto` only does `let:`-bound allocations.) -/
elab "wp_alloc_auto" : tactic =>
  runTacticGooseWp `wp_alloc_auto fun mvar g wp => do
    let saved ← saveState
    try
      mvar.assign (← iWpAllocStep g.hyps wp true none fun hyps' wp' => iWpFinish hyps' wp')
    catch _ =>
      saved.restore
      let l ← mkFreshUserName `l
      let H ← mkFreshUserName `H
      mvar.assign (← iWpAllocStep g.hyps wp false (some (l, H)) fun hyps' wp' => iWpFinish hyps' wp')

open Lean Elab Tactic Meta Qq Iris.ProofMode in
/-- `wp_alloc_anon`: perform an allocation
`GoAlloc t #v` in evaluation position (not necessarily bound by `let:`), with
inaccessible names. -/
elab "wp_alloc_anon" : tactic =>
  runTacticGooseWp `wp_alloc_anon fun mvar g wp => do
    let l ← mkFreshUserName `l
    let H ← mkFreshUserName `H
    mvar.assign (← iWpAllocStep g.hyps wp false (some (l, H)) fun hyps' wp' => iWpFinish hyps' wp')

section access_struct
variable [GooseExts] {GF : BundledGFunctors} {V : Type} [TypedPointsto (GF := GF) V]
open ProofMode

/-- Focusing on a conjunct of a right-nested `∗`-chain: here. -/
theorem sep_focus_here {X T : IProp GF} : iprop(X ∗ T) ⊣⊢ iprop(X ∗ T) := .rfl
/-- Focusing on a conjunct of a right-nested `∗`-chain: further right. -/
theorem sep_focus_there {F T X R : IProp GF} (h : T ⊣⊢ iprop(X ∗ R)) :
    iprop(F ∗ T) ⊣⊢ iprop(X ∗ (F ∗ R)) :=
  (sep_congr_right h).trans sep_left_comm
/-- Focusing on the last conjunct of a `∗`-chain. -/
theorem sep_focus_last {F X : IProp GF} : iprop(F ∗ X) ⊣⊢ iprop(X ∗ F) := sep_comm

/-- An `AccessStrict` instance for a struct field from the focusing of the field
in the struct's points-to before and after the update (with the same rest `R`). -/
theorem access_struct_field {l : Loc} {v v' : V} {dq : DFrac} {A A' R : IProp GF}
    (hP : typedPointstoDef l v dq ⊣⊢ iprop(A ∗ R))
    (hP' : typedPointstoDef l v' dq ⊣⊢ iprop(A' ∗ R)) :
    AccessStrict A A' (typedPointsto l v dq) (typedPointsto l v' dq) where
  access_strict := by
    rw [typedPointsto_unseal]; unfold typedPointstoWrap
    iintro ⟨H, %Hnn⟩
    icases hP.1 $$ H with ⟨HA, HR⟩
    iframe HA
    iintro HA'
    isplitl [HA' HR]
    · iapply hP'.2; iframe
    · ipureintro; exact Hnn

end access_struct

section access_struct_tac
open Lean Elab Tactic Meta

/-- The conjuncts of a right-nested `∗`-chain (`named` wrappers are kept). -/
meta partial def sepChain (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``Iris.BI.BIBase.sep 4 then
    return #[e.getArg! 2] ++ (← sepChain (e.getArg! 3))
  return #[e]

/-- A proof of `chain ⊣⊢ X ∗ R` (and `R`) focusing on the conjunct number `k` of
the chain `P` (`P` itself as an expression). -/
meta partial def focusPf (P : Lean.Expr) (k : Nat) : MetaM (Lean.Expr × Lean.Expr) := do
  let P' ← whnfR P
  unless P'.isAppOfArity ``Iris.BI.BIBase.sep 4 do throwError "focusPf: not a ∗"
  let F := P'.getArg! 2; let T := P'.getArg! 3
  if k == 0 then
    return (← mkAppOptM ``sep_focus_here #[none, none, F, T], T)
  -- the last conjunct of the chain
  if k == 1 && !(← whnfR T).isAppOfArity ``Iris.BI.BIBase.sep 4 then
    return (← mkAppOptM ``sep_focus_last #[none, none, F, T], F)
  let (h, R) ← focusPf T (k - 1)
  let ty ← instantiateMVars (← inferType h)
  unless ty.isAppOf ``Iris.BI.BIBase.BiEntails do throwError "focusPf: {ty}"
  let rhs ← whnfR ty.getAppArgs.back!
  let X := rhs.getArg! 2
  let FR ← mkAppOptM ``Iris.BI.BIBase.sep #[none, none, F, R]
  return (← mkAppOptM ``sep_focus_there #[none, none, F, T, X, R, h], FR)

/-- Prove an `AccessStrict` instance for a
struct field (`AccessStrict A A' (l ↦{dq} v) (l ↦{dq} v')`, with `v'` the struct
with the field updated). Linear in the number of fields: the field is focused in
the unfolded struct points-to by `sep_focus_*` lemmas (no framing). -/
elab "solve_pointsto_access_struct" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let ty ← whnfR ty
  unless ty.isAppOf ``AccessStrict do throwError "solve_pointsto_access_struct: not an AccessStrict goal"
  let args := ty.getAppArgs
  let A := args[args.size - 4]!; let A' := args[args.size - 3]!
  let P := args[args.size - 2]!; let P' := args[args.size - 1]!
  -- `P = typedPointsto l v dq`
  let P ← instantiateMVars P; let P' ← instantiateMVars P'
  let defOf (Q : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    unless Q.isAppOf ``typedPointsto do throwError "solve_pointsto_access_struct: {Q} is not a typed points-to"
    let a := Q.getAppArgs
    -- `typedPointstoDef l v dq` (same implicit arguments)
    let d ← mkAppOptM ``TypedPointsto.typedPointstoDef
      #[none, a[a.size - 5]!, a[a.size - 4]!, a[a.size - 3]!, a[a.size - 2]!, a[a.size - 1]!]
    -- unfold the instance to the chain of fields
    let some d' ← unfoldProjInst? d | throwError "solve_pointsto_access_struct: cannot unfold {d}"
    return ((d, d'.headBeta) : Lean.Expr × Lean.Expr)
  let (d, chain) ← defOf P
  let (d', chain') ← defOf P'
  let cs ← sepChain chain
  -- the field: the conjunct (up to `named`) that is `A`
  let unNamed (e : Lean.Expr) : Lean.Expr := if e.isAppOfArity ``named 3 then e.getArg! 2 else e
  let mut k? := none
  for h : i in [:cs.size] do
    if ← withReducible (isDefEq (unNamed cs[i]) A) then k? := some i; break
  let some k := k? | throwError "solve_pointsto_access_struct: field {A} not found in{indentExpr chain}"
  let (h1, R) ← focusPf chain k
  let (h2, _) ← focusPf chain' k
  -- `d ⊣⊢ A ∗ R` and `d' ⊣⊢ A' ∗ R` (definitionally)
  let ty1 ← mkAppM ``Iris.BI.BIBase.BiEntails #[d, ← mkAppM ``Iris.BI.BIBase.sep #[A, R]]
  let ty2 ← mkAppM ``Iris.BI.BIBase.BiEntails #[d', ← mkAppM ``Iris.BI.BIBase.sep #[A', R]]
  let pf ← mkAppM ``access_struct_field #[← mkExpectedTypeHint h1 ty1, ← mkExpectedTypeHint h2 ty2]
  let pf ← mkExpectedTypeHint pf (← g.getType)
  g.assign pf
  replaceMainGoal []

end access_struct_tac

end Perennial
