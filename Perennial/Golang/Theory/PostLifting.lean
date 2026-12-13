/-
The typed points-to `l ↦{dq} v`,
the classes `TypedPointsto`, `IntoValTypedUnderlying` and `IntoValTyped`, WPs
for basic Go instructions, and the typed points-to instances for primitive
types.

Notes:
* There is no `Countable` instance for interfaces: `gmap` only needs
  `DecidableEq`.
* `go.NotNamed t`/`go.NotInterface t` are proved by one instance per
  constructor of `go.GoType`. A type
  hidden behind a (non-reducible) definition is therefore not seen through; make
  such definitions `@[reducible]` (or state the instance).
* `IntoValTyped.wp_load` is not exported (it would clash with the untyped
  `Perennial.wp_load` of `GooseLang/Lifting.lean`);
  write `IntoValTyped.wp_load`. `wp_alloc` and `wp_store` are exported.
* The typed points-to notation is `l ↦{dq} v`, `l ↦ v` (full ownership) and
  `l ↦□ v` (discarded), scoped to `Perennial`.
-/
module

public import Perennial.Golang.Theory.ProofMode
public import Perennial.Golang.Theory.Display
public import Perennial.Golang.Defn.Pre
public import Perennial.GooseLang.LiftingBytes
public import Perennial.Helpers.NamedProps
public import Perennial.IrisLib.DFractional

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

/-! ## `PureWp` for calls of Go function values

(The last of the basic `PureWp` instances of `ProofMode.lean`, here because it needs
`go.PreSemantics`.) -/

section instances
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

instance wp_call_go_func (v2 : val) (f x : Binder) (e : Expr) :
    PureWp (G := G) (L := L) (v2.isPanic = false) (App (Val #(func.mk f x e)) (Val v2))
      (subst' x v2 (subst' f #(func.mk f x e) e)) := by
  have h : (#(func.mk f x e) : val) = RecV f x e := by
    rw [go.intoVal_unfold GoFunc]
  rw [h]
  exact pure_exec_pure_wp (pure_beta f x e v2)

end instances

/-! ## Underlying-type instances -/

section underlying_instances
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

instance (priority := 100) underlying_eq (t : go.GoType) : t ≤u t := ⟨rfl⟩

instance unfold_to_underlying_eq {t t' : go.GoType} [h : t <u t'] : t ≤u t' :=
  ⟨h.underlying_unfold⟩

instance is_underlying_unfold {t t' tunder : go.GoType} [h : t <u t'] [h' : t' ↓u tunder] :
    t ↓u tunder :=
  ⟨h.underlying_unfold.trans h'.is_underlying⟩

theorem underlying_trivial (t : go.GoType) : t ↓u (underlying t) := ⟨rfl⟩

end underlying_instances

/-- `go.go_zero_val_step` with the `ZeroVal V` instance determined by the
`TypeRepr t V` instance (with the binder `[ZeroVal V]` first, typeclass search
gets stuck on `ZeroVal ?V`). -/
instance (priority := high) go_zero_val_step' [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] [go.CoreSemantics] {V : Type} {zv : ZeroVal V} {t : go.GoType}
    [TypeRepr t V] : ⟦GoZeroVal t, #()⟧ ⤳ #(zero_val V) :=
  go.go_zero_val_step

/-- `go.structFieldRef_step` with the `ZeroVal V` instance determined by
`TypeRepr t V` (see `go_zero_val_step'`). -/
instance (priority := high) structFieldRef_step' [GooseExts] [GoLocalContext]
    [GoGlobalContext] [GoSemanticsFunctions] [go.CoreSemantics] (t : go.GoType) (f : GoString)
    (l : Loc) {V : Type} {zv : ZeroVal V} [TypeRepr t V] :
    ⟦StructFieldRef t f, #l⟧ ⤳[under] #(structFieldRef V f l) :=
  go.structFieldRef_step t f l

section not_named
instance notNamed_ArrayType (n : Int) (t : go.GoType) : go.NotNamed (go.ArrayType n t) := ⟨trivial⟩
instance notNamed_StructType (fds : List go.field_decl) : go.NotNamed (go.StructType fds) :=
  ⟨trivial⟩
instance notNamed_PointerType (t : go.GoType) : go.NotNamed (go.PointerType t) := ⟨trivial⟩
instance notNamed_FunctionType (sig : go.signature) : go.NotNamed (go.FunctionType sig) :=
  ⟨trivial⟩
instance notNamed_InterfaceType (elems : List go.InterfaceElem) :
    go.NotNamed (go.InterfaceType elems) := ⟨trivial⟩
instance notNamed_SliceType (t : go.GoType) : go.NotNamed (go.SliceType t) := ⟨trivial⟩
instance notNamed_MapType (k v : go.GoType) : go.NotNamed (go.MapType k v) := ⟨trivial⟩
instance notNamed_ChannelType (d : go.ChanDir) (t : go.GoType) :
    go.NotNamed (go.ChannelType d t) := ⟨trivial⟩
instance notNamed_UntypedType (n : go.TypeName) : go.NotNamed (go.UntypedType n) := ⟨trivial⟩

instance notInterface_Named (n : go.TypeName) (args : List go.GoType) :
    go.NotInterface (go.Named n args) := ⟨trivial⟩
instance notInterface_ArrayType (n : Int) (t : go.GoType) : go.NotInterface (go.ArrayType n t) :=
  ⟨trivial⟩
instance notInterface_StructType (fds : List go.field_decl) :
    go.NotInterface (go.StructType fds) := ⟨trivial⟩
instance notInterface_PointerType (t : go.GoType) : go.NotInterface (go.PointerType t) := ⟨trivial⟩
instance notInterface_FunctionType (sig : go.signature) :
    go.NotInterface (go.FunctionType sig) := ⟨trivial⟩
instance notInterface_SliceType (t : go.GoType) : go.NotInterface (go.SliceType t) := ⟨trivial⟩
instance notInterface_MapType (k v : go.GoType) : go.NotInterface (go.MapType k v) := ⟨trivial⟩
instance notInterface_ChannelType (d : go.ChanDir) (t : go.GoType) :
    go.NotInterface (go.ChannelType d t) := ⟨trivial⟩
instance notInterface_UntypedType (n : go.TypeName) : go.NotInterface (go.UntypedType n) :=
  ⟨trivial⟩

/-! The named types `Golang/Defn` defines as constants are not interface types: Go's
predeclared types other than `any` and `error` (which are interface types, reducible to
`go.InterfaceType`), the untyped types, `unsafe.Pointer` and `go.prophId`. Each is a
definition `go.Named …`, which instance search does not unfold, so `notInterface_Named` does
not apply to it. -/
instance notInterface_bool : go.NotInterface go.bool := ⟨trivial⟩
instance notInterface_string : go.NotInterface go.string := ⟨trivial⟩
instance notInterface_int : go.NotInterface go.int := ⟨trivial⟩
instance notInterface_int8 : go.NotInterface go.int8 := ⟨trivial⟩
instance notInterface_int16 : go.NotInterface go.int16 := ⟨trivial⟩
instance notInterface_int32 : go.NotInterface go.int32 := ⟨trivial⟩
instance notInterface_int64 : go.NotInterface go.int64 := ⟨trivial⟩
instance notInterface_uint : go.NotInterface go.uint := ⟨trivial⟩
instance notInterface_uint8 : go.NotInterface go.uint8 := ⟨trivial⟩
instance notInterface_uint16 : go.NotInterface go.uint16 := ⟨trivial⟩
instance notInterface_uint32 : go.NotInterface go.uint32 := ⟨trivial⟩
instance notInterface_uint64 : go.NotInterface go.uint64 := ⟨trivial⟩
instance notInterface_uintptr : go.NotInterface go.uintptr := ⟨trivial⟩
instance notInterface_float32 : go.NotInterface go.float32 := ⟨trivial⟩
instance notInterface_float64 : go.NotInterface go.float64 := ⟨trivial⟩
instance notInterface_complex64 : go.NotInterface go.complex64 := ⟨trivial⟩
instance notInterface_complex128 : go.NotInterface go.complex128 := ⟨trivial⟩
instance notInterface_untypedInt : go.NotInterface go.untypedInt := ⟨trivial⟩
instance notInterface_untypedFloat : go.NotInterface go.untypedFloat := ⟨trivial⟩
instance notInterface_untypedNil : go.NotInterface go.untypedNil := ⟨trivial⟩
instance notInterface_prophId : go.NotInterface go.prophId := ⟨trivial⟩
instance notInterface_unsafe_Pointer : go.NotInterface «unsafe».Pointer := ⟨trivial⟩
end not_named

/-! ## Typed points-to -/

section typed_pointsto_defs
variable {GF : BundledGFunctors}

/-- `TypedPointsto V` gives the typed points-to `l ↦{dq} v` for values `v : V`
(it does not mention a Go type: several Go types can share a Lean
representation `V`). -/
class TypedPointsto (V : Type) where
  typedPointstoDef : Loc → V → DFrac → IProp GF
  typedPointstoDef_dfractional : ∀ l v, DFractional (typedPointstoDef l v)
  typedPointstoDef_timeless : ∀ l v dq, Timeless (typedPointstoDef l v dq)
  typedPointsto_agree : ∀ l dq1 dq2 (v1 v2 : V),
    typedPointstoDef l v1 dq1 ⊢ typedPointstoDef l v2 dq2 -∗ ⌜v1 = v2⌝

export TypedPointsto (typedPointstoDef typedPointstoDef_dfractional
  typedPointstoDef_timeless typedPointsto_agree)

def typedPointstoWrap {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) (dq : DFrac) :
    IProp GF :=
  iprop(typedPointstoDef (GF := GF) l v dq ∗ ⌜l ≠ null⌝)

/-- The typed points-to `l ↦{dq} v` (sealed). -/
@[irreducible] def typedPointsto {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V)
    (dq : DFrac) : IProp GF :=
  typedPointstoWrap l v dq

theorem typedPointsto_unseal :
    @typedPointsto GF = @typedPointstoWrap GF := by
  funext V _ l v dq; with_unfolding_all rfl

theorem typedPointsto_unseal_eq {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V)
    (dq : DFrac) :
    typedPointsto l v dq = iprop(typedPointstoDef (GF := GF) l v dq ∗ ⌜l ≠ null⌝) := by
  rw [typedPointsto_unseal]; rfl

end typed_pointsto_defs

/-- `l ↦{dq} v`: typed points-to. -/
scoped notation:50 l:50 " ↦{" dq "} " v:50 => typedPointsto l v dq
/-- `l ↦ v`: typed points-to with full ownership. -/
scoped notation:50 l:50 " ↦ " v:50 => typedPointsto l v (DFrac.own 1)
/-- `l ↦□ v`: persistent typed points-to. -/
scoped notation:50 l:50 " ↦□ " v:50 => typedPointsto l v DFrac.discard

section typed_pointsto_props
variable {GF : BundledGFunctors}
open ProofMode

/-- For empty struct types. -/
instance true_dfractional : DFractional (fun (_ : DFrac) => (iprop(True) : IProp GF)) where
  dfractional _ _ := ⟨by iintro _; isplit <;> itrivial, by iintro _; itrivial⟩
  dfractional_persistent := inferInstance
  dfractional_persist _ := by iintro _; imodintro; itrivial

variable {V : Type} [TypedPointsto (GF := GF) V]

instance typedPointsto_dfractional (l : Loc) (v : V) :
    DFractional (fun dq => typedPointsto (GF := GF) l v dq) := by
  rw [typedPointsto_unseal]
  have := typedPointstoDef_dfractional (GF := GF) l v
  unfold typedPointstoWrap
  infer_instance

instance typedPointsto_timeless (l : Loc) (dq : DFrac) (v : V) :
    Timeless (typedPointsto (GF := GF) l v dq) := by
  rw [typedPointsto_unseal]
  have := typedPointstoDef_timeless (GF := GF) l v dq
  unfold typedPointstoWrap
  infer_instance

instance typedPointsto_as_dfractional (l : Loc) (dq : DFrac) (v : V) :
    AsDFractional (typedPointsto (GF := GF) l v dq) (fun dq => typedPointsto l v dq) dq :=
  ⟨.rfl, typedPointsto_dfractional l v⟩

instance typedPointsto_persistent (l : Loc) (v : V) :
    Persistent (typedPointsto (GF := GF) l v .discard) :=
  (typedPointsto_dfractional (GF := GF) l v).dfractional_persistent

/-- A points-to at `q1 + q2` in two parts. -/
theorem typedPointsto_frac_add (l : Loc) (v : V) (q1 q2 : Qp) :
    typedPointsto (GF := GF) l v (DFrac.own (q1 + q2)) ⊣⊢
      typedPointsto (GF := GF) l v (DFrac.own q1) ∗ typedPointsto (GF := GF) l v (DFrac.own q2) :=
  (typedPointsto_dfractional (GF := GF) l v).dfractional (DFrac.own q1) (DFrac.own q2)

/-- A points-to at `q` is two at `q.half`. -/
theorem typedPointsto_half_split (l : Loc) (v : V) (q : Qp) :
    typedPointsto (GF := GF) l v (DFrac.own q) ⊣⊢
      typedPointsto (GF := GF) l v (DFrac.own q.half) ∗
        typedPointsto (GF := GF) l v (DFrac.own q.half) := by
  have h := typedPointsto_frac_add (GF := GF) l v q.half q.half
  rw [Qp.half_add_half] at h
  exact h

/-- A points-to at half a fraction is fractional in the fraction. -/
instance typedPointsto_half_fractional (l : Loc) (v : V) :
    Fractional (fun q : Qp => typedPointsto (GF := GF) l v (DFrac.own q.half)) where
  fractional p q := by
    rw [show (p + q).half = p.half + q.half from
      Subtype.ext (by simp only [Qp.val_half, Qp.val_add]; grind)]
    exact typedPointsto_frac_add l v p.half q.half

instance typedPointsto_combine_sep_gives (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : V) :
    CombineSepGives (typedPointsto (GF := GF) l v1 dq1) (typedPointsto l v2 dq2)
      iprop(⌜v1 = v2⌝) where
  combine_sep_gives := by
    rw [typedPointsto_unseal]; unfold typedPointstoWrap
    iintro ⟨⟨H1, _⟩, ⟨H2, _⟩⟩
    icases typedPointsto_agree l dq1 dq2 v1 v2 $$ H1 H2 with %Heq
    imodintro; ipureintro; exact Heq

/-- Two points-tos at `q.half` of one location agree on the value and make one at `q`. -/
theorem typedPointsto_half_combine (l : Loc) (v w : V) (q : Qp) :
    typedPointsto (GF := GF) l v (DFrac.own q.half) ∗
        typedPointsto (GF := GF) l w (DFrac.own q.half) ⊢
      ⌜v = w⌝ ∗ typedPointsto (GF := GF) l w (DFrac.own q) := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %Heq
  subst Heq
  isplitr
  · ipureintro; rfl
  iapply (typedPointsto_half_split l v q).2
  iframe

theorem typedPointsto_split (l : Loc) (v : V) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢ typedPointstoDef l v dq := by
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  iintro ⟨H, _⟩; iexact H

theorem typedPointsto_combine (l : Loc) (v : V) (dq : DFrac) (h : l ≠ null) :
    typedPointstoDef (GF := GF) l v dq ⊢ typedPointsto l v dq := by
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  iintro H; iframe H; ipureintro; exact h

theorem typedPointsto_not_null (l : Loc) (v : V) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢ ⌜l ≠ null⌝ := by
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  iintro ⟨_, %h⟩; ipureintro; exact h

/-! The steps of `solve_typed_pointsto_agree`: agreement of a struct's points-to
(a `∗` of its field points-tos ending in `True`) from agreement of each field. -/

theorem typedPointsto_agree_wand (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : V) :
    typedPointsto (GF := GF) l v1 dq1 ⊢ typedPointsto l v2 dq2 -∗ ⌜v1 = v2⌝ := by
  iintro H1 H2; icombine H1 H2 gives %h; ipureintro; exact h

end typed_pointsto_props

section agree_lemmas
variable {GF : BundledGFunctors}
open ProofMode

theorem typedPointsto_agree_sep {P1 P2 Q1 Q2 : IProp GF} {φ ψ : Prop}
    (h1 : P1 ⊢ P2 -∗ ⌜φ⌝) (h2 : Q1 ⊢ Q2 -∗ ⌜ψ⌝) : P1 ∗ Q1 ⊢ P2 ∗ Q2 -∗ ⌜φ ∧ ψ⌝ := by
  iintro ⟨HP1, HQ1⟩ ⟨HP2, HQ2⟩
  icases h1 $$ HP1 HP2 with %h1
  icases h2 $$ HQ1 HQ2 with %h2
  ipureintro; exact ⟨h1, h2⟩

theorem typedPointsto_agree_sep_true {P1 P2 : IProp GF} {φ : Prop}
    (h1 : P1 ⊢ P2 -∗ ⌜φ⌝) : P1 ∗ True ⊢ P2 ∗ True -∗ ⌜φ⌝ := by
  iintro ⟨HP1, -⟩ ⟨HP2, -⟩
  iapply h1 $$ HP1 HP2

theorem typedPointsto_agree_true : (iprop(True) : IProp GF) ⊢ iprop(True) -∗ ⌜True⌝ := by
  iintro _ _; ipureintro; trivial

theorem typedPointsto_agree_of {P Q : IProp GF} {φ ψ : Prop} (h : P ⊢ Q -∗ ⌜φ⌝)
    (hφ : φ → ψ) : P ⊢ Q -∗ ⌜ψ⌝ :=
  h.trans (wand_mono_right (pure_mono hφ))

end agree_lemmas

/-! ## `IntoValTyped` -/

section into_val_defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- `IntoValTypedUnderlying V t_under` provides proofs that allocating, loading
and storing at any type `t` with underlying type `t_under` respects the typed
points-to for `V`. -/
class IntoValTypedUnderlying (V : outParam Type) (t_under : go.GoType) [ZeroVal V]
    [TypedPointsto (GF := GF) V] [GoSemanticsFunctions] : Prop where
  wp_alloc_def : ∀ {s : Stuckness} {E : CoPset} {t : go.GoType} [t ↓u t_under] (v : V),
    {{ (True : IProp GF) }} (App (Val (GoInstruction (GoAlloc t))) (Val #v)) @ s; E
    {{ (l : Loc), RET #l; l ↦ v }}
  wp_load_def : ∀ {s : Stuckness} {E : CoPset} {t : go.GoType} [t ↓u t_under] (l : Loc)
      (dq : DFrac) (v : V),
    {{ (l ↦{dq} v : IProp GF) }} (App (Val (GoInstruction (GoLoad t))) (Val #l)) @ s; E
    {{ RET #v; l ↦{dq} v }}
  wp_store_def : ∀ {s : Stuckness} {E : CoPset} {t : go.GoType} [t ↓u t_under] (l : Loc)
      (v w : V),
    {{ (l ↦ v : IProp GF) }} (App (Val (GoInstruction (GoStore t))) (Val (PairV #l #w))) @ s; E
    {{ RET #(); l ↦ w }}
  type_repr_def : go.TypeReprUnderlying t_under V

/-- `IntoValTyped V t`: allocating, loading and storing at Go type `t` respects
the typed points-to for `V`. -/
class IntoValTyped (V : outParam Type) (t : go.GoType) [ZeroVal V] [TypedPointsto (GF := GF) V]
    [GoSemanticsFunctions] : Prop where
  wp_alloc : ∀ {s : Stuckness} {E : CoPset} (v : V),
    {{ (True : IProp GF) }} (App (Val (GoInstruction (GoAlloc t))) (Val #v)) @ s; E
    {{ (l : Loc), RET #l; l ↦ v }}
  wp_load : ∀ {s : Stuckness} {E : CoPset} (l : Loc) (dq : DFrac) (v : V),
    {{ (l ↦{dq} v : IProp GF) }} (App (Val (GoInstruction (GoLoad t))) (Val #l)) @ s; E
    {{ RET #v; l ↦{dq} v }}
  wp_store : ∀ {s : Stuckness} {E : CoPset} (l : Loc) (v w : V),
    {{ (l ↦ v : IProp GF) }} (App (Val (GoInstruction (GoStore t))) (Val (PairV #l #w))) @ s; E
    {{ RET #(); l ↦ w }}
  [type_repr : TypeRepr t V]

attribute [instance] IntoValTyped.type_repr
export IntoValTyped (wp_alloc wp_store)

instance underlying_to_into_val_typed {V : Type} {t_under : go.GoType} {zv : ZeroVal V}
    {tp : TypedPointsto (GF := GF) V} [GoSemanticsFunctions] [go.PreSemantics] {t : go.GoType}
    [t ↓u t_under] [h : IntoValTypedUnderlying (GF := GF) V t_under] :
    IntoValTyped (GF := GF) V t where
  wp_alloc v := h.wp_alloc_def v
  wp_load l dq v := h.wp_load_def l dq v
  wp_store l v w := h.wp_store_def l v w
  type_repr := by
    have := h.type_repr_def
    infer_instance

end into_val_defs

/-! ## WPs for basic Go instructions -/

section go_wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

instance pure_wp_go_step_det (i : GoInstruction) (v : val) (e : Expr)
    [h : go.IsGoStepPureDet i v e] :
    PureWp (G := G) (L := L) (v.isPanic = false) (App (Val (GoInstruction i)) (Val v)) e where
  pure_wp_wp s E Φ K hv := by
    have hdet := h.isGoStep_det
    have hpure := h.isGoStep_pure_det
    iintro HΦ
    iapply wp_GoInstruction K i v Φ (fun gs => ⟨e, gs, (hdet gs gs e).2 ⟨by rw [hpure], rfl⟩⟩) hv
    inext
    iintro %e' %gs %gs' %Hstep Hlc Hctx
    obtain ⟨Hp, rfl⟩ := (hdet gs gs' e').1 Hstep
    rw [hpure] at Hp
    subst Hp
    imodintro
    iframe Hctx
    iapply HΦ $$ Hlc

/-- (Time receipts) A deterministic pure Go instruction step
that also yields an exclusive time receipt `⧗ 1` (`wp_GoInstruction_receipt`).
Use it with `wp_bind` on the instruction, before `wp_auto` takes the step. -/
theorem wp_go_step_receipt (i : GoInstruction) (v : val) (e : Expr)
    [h : go.IsGoStepPureDet i v e] {s : Stuckness} {E : CoPset} (Φ : val → IProp GF)
    (K : List EctxItem) (hv : v.isPanic = false) :
    ▷ (⧗ 1 -∗ £ 1 -∗ WP (fill K e) @ s; E {{ Φ }})
    ⊢ WP (fill K (App (Val (GoInstruction i)) (Val v))) @ s; E {{ Φ }} := by
  have hdet := h.isGoStep_det
  have hpure := h.isGoStep_pure_det
  iintro HΦ
  iapply wp_GoInstruction_receipt K i v Φ (fun gs => ⟨e, gs, (hdet gs gs e).2 ⟨by rw [hpure], rfl⟩⟩) hv
  inext
  iintro %e' %gs %gs' %Hstep Hlc Hr Hctx
  obtain ⟨Hp, rfl⟩ := (hdet gs gs' e').1 Hstep
  rw [hpure] at Hp
  subst Hp
  imodintro
  iframe Hctx
  iapply HΦ $$ Hr Hlc

/-- `wp_go_step_receipt` with an empty evaluation context (use after `wp_bind`). -/
theorem wp_go_step_receipt' (i : GoInstruction) (v : val) (e : Expr)
    [h : go.IsGoStepPureDet i v e] {s : Stuckness} {E : CoPset} (Φ : val → IProp GF)
    (hv : v.isPanic = false) :
    ▷ (⧗ 1 -∗ £ 1 -∗ WP e @ s; E {{ Φ }})
    ⊢ WP (App (Val (GoInstruction i)) (Val v)) @ s; E {{ Φ }} :=
  wp_go_step_receipt i v e Φ [] hv

/-- `wp_go_step_receipt` that also increments a persistent time receipt. -/
theorem wp_go_step_preceipt (i : GoInstruction) (v : val) (e : Expr)
    [h : go.IsGoStepPureDet i v e] {s : Stuckness} {E : CoPset} (Φ : val → IProp GF)
    (K : List EctxItem) (m : Nat) (hv : v.isPanic = false) :
    ⧖ m ∗ ▷ (⧗ 1 -∗ ⧖ (m + 1) -∗ £ 1 -∗ WP (fill K e) @ s; E {{ Φ }})
    ⊢ WP (fill K (App (Val (GoInstruction i)) (Val v))) @ s; E {{ Φ }} := by
  have hdet := h.isGoStep_det
  have hpure := h.isGoStep_pure_det
  iintro ⟨Hm, HΦ⟩
  iapply wp_GoInstruction_preceipt K i v Φ m (fun gs => ⟨e, gs, (hdet gs gs e).2 ⟨by rw [hpure], rfl⟩⟩) hv
  iframe Hm
  inext
  iintro %e' %gs %gs' %Hstep Hlc Hr Hm' Hctx
  obtain ⟨Hp, rfl⟩ := (hdet gs gs' e').1 Hstep
  rw [hpure] at Hp
  subst Hp
  imodintro
  iframe Hctx
  iapply HΦ $$ Hr Hm' Hlc

/-- `wp_go_step_preceipt` with an empty evaluation context (use after `wp_bind`). -/
theorem wp_go_step_preceipt' (i : GoInstruction) (v : val) (e : Expr)
    [go.IsGoStepPureDet i v e] {s : Stuckness} {E : CoPset} (Φ : val → IProp GF)
    (m : Nat) (hv : v.isPanic = false) :
    ⧖ m ∗ ▷ (⧗ 1 -∗ ⧖ (m + 1) -∗ £ 1 -∗ WP e @ s; E {{ Φ }})
    ⊢ WP (App (Val (GoInstruction i)) (Val v)) @ s; E {{ Φ }} :=
  wp_go_step_preceipt i v e Φ [] m hv

variable {s : Stuckness} {E : CoPset}

theorem wp_GoPrealloc_pos :
    {{ (True : IProp GF) }} (App (Val (GoInstruction GoPrealloc)) (Val #())) @ s; E
    {{ (l : Loc), RET #l; ⌜0 < l.addr ∧ l.addr < maxAddr⌝ }} := by
  iintro %Φ _ HΦ
  have hstep : is_go_step_pure GoPrealloc #() = _ := go.go_prealloc_step
  iapply wp_GoInstruction' (s := s) (E := E) GoPrealloc #() Φ
    (fun gs => ⟨Val #(⟨1⟩ : Loc), gs, by
      refine ⟨?_, rfl⟩
      show is_go_step_pure GoPrealloc #() _
      rw [hstep]; exact ⟨⟨1⟩, by decide, by decide, rfl⟩⟩)
  inext
  iintro %e' %gs %gs' %Hstep _ Hctx
  obtain ⟨Hp, rfl⟩ := Hstep
  have Hp' : is_go_step_pure GoPrealloc #() e' := Hp
  rw [hstep] at Hp'
  obtain ⟨l, Hl, Hl', rfl⟩ := Hp'
  imodintro
  iframe Hctx
  iapply wp_value'
  iapply HΦ
  ipureintro; exact ⟨Hl, Hl'⟩

theorem wp_GoPrealloc :
    {{ (True : IProp GF) }} (App (Val (GoInstruction GoPrealloc)) (Val #())) @ s; E
    {{ (l : Loc), RET #l; ⌜l ≠ null⌝ }} := by
  iintro %Φ _ HΦ
  iapply wp_GoPrealloc_pos
  · itrivial
  inext
  iintro %l %Hl
  iapply HΦ
  ipureintro; intro h; rw [h] at Hl; simp [null] at Hl

theorem wp_AngelicExit (Φ : val → IProp GF) :
    ⊢ WP (App (Val (GoInstruction AngelicExit)) (Val #())) @ s; E {{ Φ }} := by
  have hstep : is_go_step_pure AngelicExit #() = _ := go.angelic_exit_step
  iloeb as IH
  iapply wp_GoInstruction' (s := s) (E := E) AngelicExit #() Φ
    (fun gs => ⟨_, gs, by
      refine ⟨?_, rfl⟩
      show is_go_step_pure AngelicExit #() _
      rw [hstep]⟩)
  inext
  iintro %e' %gs %gs' %Hstep _ Hctx
  obtain ⟨Hp, rfl⟩ := Hstep
  have Hp' : is_go_step_pure AngelicExit #() e' := Hp
  rw [hstep] at Hp'
  subst Hp'
  imodintro
  iframe Hctx
  iexact IH

theorem wp_PackageInitCheck (pkg : GoString) (σ : GMap GoString Bool) :
    {{ ownGoState (GF := GF) σ }} (App (Val (GoInstruction (PackageInitCheck pkg))) (Val #())) @ s; E
    {{ RET #((σ !! pkg).getD false); ownGoState σ }} := by
  iintro %Φ Hown HΦ
  iapply wp_GoInstruction' (s := s) (E := E) (PackageInitCheck pkg) #() Φ
    (fun gs => ⟨_, gs, rfl, rfl, rfl⟩)
  inext
  iintro %e' %gs %gs' %Hstep _ Hauth
  obtain ⟨-, rfl, rfl⟩ := Hstep
  icombine Hauth Hown gives %Heq
  subst Heq
  imodintro
  iframe Hauth
  iapply wp_value'
  iapply HΦ $$ Hown

/-- Starting the initialization of a package that is not initialized (`h`, found by
`wp_PackageInitCheck`). The semantics also allows restarting an initialized package; the
logic does not, so that an initialized package stays initialized (`ownGoStateLb`). -/
theorem wp_PackageInitStart (pkg : GoString) (σ : GMap GoString Bool)
    (h : (σ !! pkg).getD false = false := by assumption) :
    {{ ownGoState (GF := GF) σ }} (App (Val (GoInstruction (PackageInitStart pkg))) (Val #())) @ s; E
    {{ RET #(); ownGoState (<[pkg := false]> σ) }} := by
  iintro %Φ Hown HΦ
  iapply wp_GoInstruction' (s := s) (E := E) (PackageInitStart pkg) #() Φ
    (fun gs => ⟨_, _, rfl, rfl, rfl⟩)
  inext
  iintro %e' %gs %gs' %Hstep _ Hauth
  obtain ⟨-, rfl, rfl⟩ := Hstep
  icombine Hauth Hown gives %Heq
  subst Heq
  imod ownGoState_update_start gs gs pkg h $$ Hown Hauth with ⟨Hown, Hauth⟩
  imodintro
  iframe Hauth
  iapply wp_value'
  iapply HΦ $$ Hown

theorem wp_PackageInitFinish (pkg : GoString) (σ : GMap GoString Bool) :
    {{ ownGoState (GF := GF) σ }} (App (Val (GoInstruction (PackageInitFinish pkg))) (Val #())) @ s; E
    {{ RET #(); ownGoState (<[pkg := true]> σ) }} := by
  iintro %Φ Hown HΦ
  iapply wp_GoInstruction' (s := s) (E := E) (PackageInitFinish pkg) #() Φ
    (fun gs => ⟨_, _, rfl, rfl, rfl⟩)
  inext
  iintro %e' %gs %gs' %Hstep _ Hauth
  obtain ⟨-, rfl, rfl⟩ := Hstep
  icombine Hauth Hown gives %Heq
  subst Heq
  imod ownGoState_update_finish gs gs pkg $$ Hown Hauth with ⟨Hown, Hauth⟩
  imodintro
  iframe Hauth
  iapply wp_value'
  iapply HΦ $$ Hown

end go_wps

section go_wps2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
variable {s : Stuckness} {E : CoPset}

theorem wp_GlobalAlloc (v : GoString) (t : go.GoType) {V : Type} [ZeroVal V]
    [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] :
    {{ (True : IProp GF) }} (App (Val (go.GlobalAlloc v t)) (Val #())) @ s; E
    {{ RET #(); globalAddr v ↦ zero_val V }} := by
  rw [go.GlobalAlloc_unseal]
  iintro %Φ _ HΦ
  wp_call
  wp_apply_core wp_alloc (zero_val V)
  iintro %l Hl
  wp_pures
  by_cases h : l = globalAddr v
  · subst h
    simp only [decide_true]
    wp_pures
    iapply HΦ $$ Hl
  · simp only [h, decide_false]
    wp_pures
    iapply wp_AngelicExit

end go_wps2

/-! ## Helper lemmas for establishing `IntoValTyped` -/

section mem_lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable {s : Stuckness} {E : CoPset}

theorem _internal_wp_untyped_read (l : Loc) (dq : DFrac) (v : val) (Hv : v.isPanic = false) :
    {{ ▷ heapPointsto (GF := GF) l dq v }} (App (Val Read) (Val #l)) @ s; E
    {{ RET v; heapPointsto l dq v }} := by
  iintro %Φ Hl HΦ
  wp_call
  wp_apply_core wp_start_read l dq v $$ Hl
  iintro ⟨Hst, Hrest⟩
  wp_pures
  wp_apply_core wp_finish_read l dq v $$ [Hst Hrest]
  · iframe
  iintro Hl
  wp_pures
  iapply HΦ $$ Hl

theorem _internal_wp_untyped_store (l : Loc) (v v' : val) (Hv' : v'.isPanic = false) :
    {{ ▷ heapPointsto (GF := GF) l (.own 1) v }} (App (App (Val Store) (Val #l)) (Val v')) @ s; E
    {{ RET #(); heapPointsto l (.own 1) v' }} := by
  iintro %Φ Hl HΦ
  wp_call
  wp_apply_core wp_prepare_write l v $$ Hl
  iintro ⟨Hl, Hl'⟩
  wp_pures
  wp_apply_core wp_finish_store l v' v Hv' $$ [Hl Hl']
  · iframe
  iintro Hl
  iapply HΦ $$ Hl

end mem_lemmas

/-! ## Typed points-to instances for primitive types -/

noncomputable section typed_pointsto_instances
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
open ProofMode

instance typedPointsto_unit : TypedPointsto (GF := GF) Unit where
  typedPointstoDef l _ _ := iprop(⌜l ≠ null⌝)
  typedPointstoDef_dfractional _ _ := inferInstance
  typedPointstoDef_timeless _ _ _ := inferInstance
  typedPointsto_agree _ _ _ v1 v2 := by
    iintro _ _; ipureintro; cases v1; cases v2; rfl

/-- A typed points-to given by `heapPointsto l dq #v`, for `V` with an injective
`intoVal`. -/
def heapTypedPointsto (V : Type) (hinj : Function.Injective (intoVal (V := V))) :
    TypedPointsto (GF := GF) V where
  typedPointstoDef l v dq := heapPointsto l dq #v
  typedPointstoDef_dfractional l v := heapPointsto_dfractional l #v
  typedPointstoDef_timeless l v dq := heapPointsto_timeless l dq #v
  typedPointsto_agree l dq1 dq2 v1 v2 := by
    iintro H1 H2
    icombine H1 H2 gives % ⟨_, Heq⟩
    ipureintro; exact hinj Heq

theorem typedPointstoDef_heap (V : Type) (hinj : Function.Injective (intoVal (V := V)))
    (l : Loc) (v : V) (dq : DFrac) :
    @typedPointstoDef GF V (heapTypedPointsto V hinj) l v dq = heapPointsto l dq #v := rfl

instance bytesPointsto_dfractional (l : Loc) (bs : List w8) :
    DFractional (fun dq => bytesPointsto (GF := GF) l dq bs) := by
  induction bs generalizing l with
  | nil => unfold bytesPointsto; infer_instance
  | cons b bs ih =>
    unfold bytesPointsto
    haveI := ih (l +ₗ 1)
    infer_instance

theorem bytesPointsto_agree (l : Loc) (dq1 dq2 : DFrac) (bs1 bs2 : List w8)
    (hlen : bs1.length = bs2.length) :
    bytesPointsto (GF := GF) l dq1 bs1 ⊢ bytesPointsto l dq2 bs2 -∗ ⌜bs1 = bs2⌝ := by
  induction bs1 generalizing l bs2 with
  | nil => cases bs2 with
    | nil => iintro _ _; ipureintro; rfl
    | cons => simp at hlen
  | cons b bs1 ih => cases bs2 with
    | nil => simp at hlen
    | cons b' bs2 =>
      unfold bytesPointsto
      iintro ⟨H1, R1⟩ ⟨H2, R2⟩
      icases heapPointsto_agree l dq1 dq2 _ _ $$ [H1 H2] with %Heq
      · iframe
      icases ih (l +ₗ 1) bs2 (by simpa using hlen) $$ R1 R2 with %Hr
      ipureintro
      cases Heq; rw [Hr]

theorem bytesPointsto_non_null (l : Loc) (dq : DFrac) (bs : List w8) (h : bs ≠ []) :
    bytesPointsto (GF := GF) l dq bs ⊢ bytesPointsto l dq bs ∗ ⌜l ≠ null⌝ := by
  cases bs with
  | nil => exact absurd rfl h
  | cons b bs =>
    unfold bytesPointsto
    iintro ⟨Hb, Hbs⟩
    icases heapPointsto_non_null l dq _ $$ Hb with %Hnn
    iframe Hb Hbs
    ipureintro; exact Hnn

theorem natBytes_inj (w : Nat) (x y : BitVec (8 * w)) (h : natBytes w x.toNat = natBytes w y.toNat) :
    x = y := by
  have := congrArg bytesNat h
  have hp : (256 : Nat) ^ w = 2 ^ (8 * w) := by rw [Nat.pow_mul]
  rw [bytesNat_natBytes, bytesNat_natBytes, hp, Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt y.isLt] at this
  exact BitVec.eq_of_toNat_eq this

/-- A typed points-to of the integer and float representations: the `w` little-endian bytes of
the value, at any address (an `unsafe` view over byte memory need not be aligned). -/
@[instance_reducible] def bytesTypedPointsto (w : Nat) : TypedPointsto (GF := GF) (BitVec (8 * w)) where
  typedPointstoDef l v dq := bytesPointsto l dq (natBytes w v.toNat)
  typedPointstoDef_dfractional l v := inferInstance
  typedPointstoDef_timeless l v dq := inferInstance
  typedPointsto_agree l dq1 dq2 v1 v2 := by
    iintro H1 H2
    icases bytesPointsto_agree l dq1 dq2 _ _ (by simp [natBytes_length]) $$ H1 H2 with %Heq
    ipureintro; exact natBytes_inj w v1 v2 Heq

theorem typedPointstoDef_bytes (w : Nat) (l : Loc) (v : BitVec (8 * w)) (dq : DFrac) :
    @typedPointstoDef GF _ (bytesTypedPointsto w) l v dq =
      bytesPointsto l dq (natBytes w v.toNat) := rfl

instance typedPointsto_loc : TypedPointsto (GF := GF) Loc :=
  heapTypedPointsto Loc go.intoVal_inj
instance typedPointsto_w64 : TypedPointsto (GF := GF) w64 :=
  bytesTypedPointsto 8
instance typedPointsto_w32 : TypedPointsto (GF := GF) w32 :=
  bytesTypedPointsto 4
instance typedPointsto_w16 : TypedPointsto (GF := GF) w16 :=
  bytesTypedPointsto 2

theorem typedPointstoDef_w64 (l : Loc) (v : w64) (dq : DFrac) :
    typedPointstoDef (GF := GF) l v dq =
      bytesPointsto l dq (natBytes 8 v.toNat) := rfl
theorem typedPointstoDef_w32 (l : Loc) (v : w32) (dq : DFrac) :
    typedPointstoDef (GF := GF) l v dq =
      bytesPointsto l dq (natBytes 4 v.toNat) := rfl
theorem typedPointstoDef_w16 (l : Loc) (v : w16) (dq : DFrac) :
    typedPointstoDef (GF := GF) l v dq =
      bytesPointsto l dq (natBytes 2 v.toNat) := rfl
instance typedPointsto_w8 : TypedPointsto (GF := GF) w8 :=
  heapTypedPointsto w8 go.intoVal_inj
instance typedPointsto_bool : TypedPointsto (GF := GF) Bool :=
  heapTypedPointsto Bool go.intoVal_inj
instance typedPointsto_string : TypedPointsto (GF := GF) GoString :=
  heapTypedPointsto GoString go.intoVal_inj
instance typedPointsto_slice : TypedPointsto (GF := GF) GoSlice :=
  heapTypedPointsto GoSlice go.intoVal_inj
instance typedPointsto_interface : TypedPointsto (GF := GF) GoInterface :=
  heapTypedPointsto GoInterface go.intoVal_inj
instance typedPointsto_proph_id : TypedPointsto (GF := GF) proph_id :=
  heapTypedPointsto proph_id go.intoVal_inj

include hG in
theorem intoVal_inj_func : Function.Injective (intoVal (V := GoFunc)) := by
  intro f1 f2 h
  rw [go.intoVal_unfold GoFunc] at h
  cases f1; cases f2; cases h; rfl

instance typedPointsto_func : TypedPointsto (GF := GF) GoFunc :=
  heapTypedPointsto GoFunc (intoVal_inj_func (hG := hG))

end typed_pointsto_instances

/-! ## `IntoValTypedUnderlying` instances for primitive types -/

/-- Internal Go steps (`⤳[internal]`) as untagged steps. Used as a local
instance to prove `IntoValTyped` instances. -/
theorem go.tagged_internal_inst [GooseExts] [GoLocalContext] [GoGlobalContext]
    {instr : GoInstruction} {args : val} {e : Expr} [h : ⟦instr, args⟧ ⤳[internal] e] :
    ⟦instr, args⟧ ⤳ e :=
  h.isGoStep_det_internal

section into_val_typed_instances
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
open ProofMode

attribute [local instance] go.tagged_internal_inst

theorem heapPointsto_non_null_dup (l : Loc) (dq : DFrac) (v : val) :
    heapPointsto (GF := GF) l dq v ⊢ heapPointsto l dq v ∗ ⌜l ≠ null⌝ := by
  unfold heapPointsto
  iintro ⟨%Hl, H⟩
  iframe H
  isplit <;> ipureintro
  · exact Hl
  · intro h; rw [h] at Hl; simp [null] at Hl

/-- Prove `IntoValTypedUnderlying V t` for a type whose typed points-to is
`heapPointsto l dq #v` and which is allocated, loaded and stored with the
untyped primitives. -/
macro "solve_into_val_typed" : tactic => `(tactic| (
  constructor
  all_goals try simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_heap]
  · intro s E t _ v
    iintro %Φ _ HΦ
    wp_pures
    wp_apply_core wp_alloc_untyped _ (isPanic_intoVal _)
    iintro %l Hl
    icases heapPointsto_non_null_dup l _ _ $$ Hl with ⟨Hl, %Hnn⟩
    iapply HΦ
    iframe Hl
    ipureintro; exact Hnn
  · intro s E t _ l dq v
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hl, %Hnn⟩
    wp_pures
    wp_apply_core _internal_wp_untyped_read l dq _ (isPanic_intoVal _) $$ Hl
    iintro Hl
    iapply HΦ
    iframe Hl
    ipureintro; exact Hnn
  · intro s E t _ l v w
    iintro %Φ Hl HΦ
    icases Hl with ⟨Hl, %Hnn⟩
    wp_pures
    wp_apply_core _internal_wp_untyped_store l _ _ (isPanic_intoVal _) $$ Hl
    iintro Hl
    iapply HΦ
    iframe Hl
    ipureintro; exact Hnn
  · infer_instance))

instance intoVal_typed_loc (t : go.GoType) :
    IntoValTypedUnderlying (GF := GF) Loc (go.PointerType t) := by
  solve_into_val_typed

instance intoVal_typed_func (sig : go.signature) :
    IntoValTypedUnderlying (GF := GF) GoFunc (go.FunctionType sig) := by
  solve_into_val_typed

instance intoVal_typed_slice (t : go.GoType) :
    IntoValTypedUnderlying (GF := GF) GoSlice (go.SliceType t) := by
  solve_into_val_typed

instance intoVal_typed_interface (elems : List go.InterfaceElem) :
    IntoValTypedUnderlying (GF := GF) GoInterface (go.InterfaceType elems) := by
  solve_into_val_typed

instance intoVal_typed_chan (t : go.GoType) (b : go.ChanDir) :
    IntoValTypedUnderlying (GF := GF) GoChan (go.ChannelType b t) := by
  solve_into_val_typed

instance intoVal_typed_map (k v : go.GoType) :
    IntoValTypedUnderlying (GF := GF) GoMap (go.MapType k v) := by
  solve_into_val_typed

end into_val_typed_instances

/-! ## Struct points-to tactics -/

/-- `iStructNamed H`: split a typed points-to `H : l ↦{dq} v` for a struct
into its (named) field points-tos. -/
macro "iStructNamed " H:ident : tactic =>
  `(tactic| (
    icases typedPointsto_split _ _ _ $$ $H:ident with $H:ident
    try simp only [TypedPointsto.typedPointstoDef]
    iNamed $H:ident))
/-- `iStructNamedSuffix H "suf"`: `iStructNamed H`, adding the suffix `suf` to the names. -/
macro "iStructNamedSuffix " H:ident suff:str : tactic =>
  `(tactic| (
    icases typedPointsto_split _ _ _ $$ $H:ident with $H:ident
    try simp only [TypedPointsto.typedPointstoDef]
    iNamedSuffix $H:ident $suff))
/-- `iStructNamedPrefix H "pre"`: `iStructNamed H`, adding the prefix `pre` to the names. -/
macro "iStructNamedPrefix " H:ident pref:str : tactic =>
  `(tactic| (
    icases typedPointsto_split _ _ _ $$ $H:ident with $H:ident
    try simp only [TypedPointsto.typedPointstoDef]
    iNamedPrefix $H:ident $pref))

theorem typedPointsto_not_null_dup [GooseExts] {GF : BundledGFunctors} {V : Type}
    [TypedPointsto (GF := GF) V] (l : Loc) (v : V) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢ typedPointsto l v dq ∗ ⌜l ≠ null⌝ := by
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  iintro ⟨H, %h⟩
  iframe H
  isplit <;> ipureintro <;> exact h

/-- Prove `typedPointstoDef_dfractional` for a struct. -/
macro "solve_typed_pointsto_dfractional" : tactic =>
  `(tactic| (intros; simp only [named]; infer_instance))

/-- Prove `typedPointstoDef_timeless` for a struct. -/
macro "solve_typed_pointsto_timeless" : tactic =>
  `(tactic| (intros; simp only [named]; infer_instance))

section agree_tactic
open Lean Meta Elab Tactic

/-- The constant `n`, whose first argument is `GF : BundledGFunctors.{us}`, at the
universe levels `us`. -/
meta def agreeConst (n : Name) (us : List Level) : MetaM Lean.Expr := do
  let info ← getConstInfo n
  let .forallE _ (.const _ ls) _ _ := info.type | throwError "agreeConst {n}"
  return .const n <| info.levelParams.map fun p =>
    match (ls.zip us).find? (·.1 == .param p) with
    | some (_, u) => u
    | none => .zero

/-- `e` without `named` and beta-redexes at its head. -/
meta partial def agreeNorm (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.headBeta
  if e.isAppOfArity ``named 3 then agreeNorm e.appArg! else
  let e' ← whnfR e
  if e' == e then return e else agreeNorm e'

meta def agreeIsTrue (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``Iris.BI.BIBase.pure 3 && e.appArg!.isConstOf ``True

/-- For `P1`, `P2` the `∗` of field points-tos (ending in `True`) at the same
locations, `(φ, h)` with `h : P1 ⊢ P2 -∗ ⌜φ⌝` and `φ` the conjunction of the
fields' equalities. The proof term is built directly (no unification or proof
mode), so its size is linear in the number of fields. -/
meta partial def agreeChain (us : List Level) (GF P1 P2 : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let P1 ← agreeNorm P1
  let P2 ← agreeNorm P2
  if P1.isAppOfArity ``Iris.BI.BIBase.sep 4 && P2.isAppOfArity ``Iris.BI.BIBase.sep 4 then
    let A1 := P1.appFn!.appArg!; let B1 := P1.appArg!
    let A2 := P2.appFn!.appArg!; let B2 := P2.appArg!
    let (φ, h1) ← agreeChain us GF A1 A2
    if agreeIsTrue (← agreeNorm B1) && agreeIsTrue (← agreeNorm B2) then
      return (φ, mkAppN (← agreeConst ``typedPointsto_agree_sep_true us) #[GF, A1, A2, φ, h1])
    let (ψ, h2) ← agreeChain us GF B1 B2
    return (mkAnd φ ψ,
      mkAppN (← agreeConst ``typedPointsto_agree_sep us) #[GF, A1, A2, B1, B2, φ, ψ, h1, h2])
  else if P1.isAppOfArity ``typedPointsto 6 && P2.isAppOfArity ``typedPointsto 6 then
    -- `@typedPointsto GF V inst l v dq`
    let a1 := P1.getAppArgs; let a2 := P2.getAppArgs
    unless a1[1]! == a2[1]! && a1[2]! == a2[2]! && a1[3]! == a2[3]! do
      throwError "solve_typed_pointsto_agree: points-tos at different locations or types"
    let h := mkAppN (← agreeConst ``typedPointsto_agree_wand us)
      #[GF, a1[1]!, a1[2]!, a1[3]!, a1[5]!, a2[5]!, a1[4]!, a2[4]!]
    return (← mkEq a1[4]! a2[4]!, h)
  else if agreeIsTrue P1 && agreeIsTrue P2 then
    return (mkConst ``True, mkApp (← agreeConst ``typedPointsto_agree_true us) GF)
  else throwError "solve_typed_pointsto_agree: not a field points-to: {P1}"

/-- `φ → v1 = v2`, for `φ` the equalities of all fields of the structure values
`v1`, `v2` in order, by the constructor's injectivity (`mk.injEq`) and structure
eta. -/
meta def agreeFinish (φ v1 v2 : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnf (← inferType v1)
  let .const S us := ty.getAppFn | throwError "solve_typed_pointsto_agree: not a structure"
  let some info := getStructureInfo? (← getEnv) S
    | throwError "solve_typed_pointsto_agree: not a structure"
  let ctor := getStructureCtor (← getEnv) S
  let params := ty.getAppArgs
  withLocalDeclD `h φ fun h => do
    let pf ← if info.fieldNames.isEmpty then mkEqRefl v1 else
      let projs (v : Lean.Expr) := info.fieldNames.map fun f =>
        mkAppN (.const (S ++ f) us) (params.push v)
      let inj := mkAppN (.const (ctor.name ++ `injEq) us) (params ++ projs v1 ++ projs v2)
      let some (_, _, rhs) := (← whnfR (← inferType inj)).eq?
        | throwError "solve_typed_pointsto_agree: injEq"
      unless ← isDefEq rhs φ do
        throwError "solve_typed_pointsto_agree: the fields are not those of {S} in order"
      mkEqMPR inj h
    unless ← isDefEq (← inferType pf) (← mkEq v1 v2) do
      throwError "solve_typed_pointsto_agree: eta"
    mkLambdaFVars #[h] pf

/-- Prove `typedPointsto_agree` for a struct whose typed points-to is the `∗` of
its field points-tos, in field order and ending in `True` (the shape goose
emits). Builds the proof term directly from `typedPointsto_agree_sep` and the
fields' `typedPointsto_agree_wand`, without the proof mode: the term is linear
in the number of fields. -/
elab "solve_typed_pointsto_agree" : tactic => do
  let (#[_, _, _, v1, v2], g) ← (← getMainGoal).introN 5
    | throwError "solve_typed_pointsto_agree: intro"
  let v1 := mkFVar v1; let v2 := mkFVar v2
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    let_expr Iris.BI.Entails _ _ P R := ty | throwError "solve_typed_pointsto_agree: {ty}"
    let_expr Iris.BI.BIBase.wand _ _ Q _ := (← whnfR R)
      | throwError "solve_typed_pointsto_agree: {R}"
    let .app (.const ``Iris.IProp _) GF ← instantiateMVars (← inferType P)
      | throwError "solve_typed_pointsto_agree: not an IProp"
    let .const _ us ← instantiateMVars (← inferType GF)
      | throwError "solve_typed_pointsto_agree: GF"
    let (φ, h) ← agreeChain us GF P Q
    let fin ← agreeFinish φ v1 v2
    g.assign (mkAppN (← agreeConst ``typedPointsto_agree_of us)
      #[GF, P, Q, φ, ← mkEq v1 v2, h, fin])
    replaceMainGoal []

end agree_tactic

section tactics
open Lean Qq Iris.ProofMode

/-- All hypotheses of `hyps`: `(name, ivar, p, ty)`. (A helper of the tactics of
`Mem.lean`, `Pkg.lean` and `Auto.lean`.) -/
def hypsList {u} {prop : Q(Type u)} {bi : Q(BI $prop)} :
    ∀ {e}, Hyps bi e → List (Name × IVarId × Q(Bool) × Q($prop))
  | _, .emp _ => []
  | _, .hyp _ name ivar p ty _ => [(name, ivar, p, ty)]
  | _, .sep _ _ _ _ lhs rhs => hypsList rhs ++ hypsList lhs

end tactics

end Perennial
