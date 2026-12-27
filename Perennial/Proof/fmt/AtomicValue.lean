/-
`fmt`'s `%v` of an `atomic.Value` that holds a map with string keys and boolean elements (Go prints
the value the `atomic.Value` holds, a field of it that is not exported): `holds_stored`, that the map
is a printable value (`HoldsTree`), and `Sprintf_atomicValue_of`, what `Sprintf` returns, from its spec
(`Results` has the linked `fmt.wp_Sprintf_atomicValue`).
-/
module

public import Perennial.Spec.fmt.Sprintf
public import Perennial.Proof.fmt.ValueTreeLemmas
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace fmt

section atomicValue
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [fmt_sem : fmt.Assumptions] [atomic_sem : sync.atomic.Assumptions]

theorem noMethodType_atomicValue : NoMethodType sync.atomic.Value.ty := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold SwitchType sync.atomic.Value.ty reflect.Value.ty
    simp [go.bool, go.float32, go.float64, go.complex64, go.complex128, go.int, go.int8, go.int16,
      go.int32, go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.string]
  · unfold sync.atomic.Value.ty; decide
  all_goals go_type_set

/-- The interface that `v.Store(m)` puts in an `atomic.Value`, for `m` a `map[F]bool`. -/
abbrev stored (F : go.GoType) (m : Loc) : GoInterface :=
  interface.mkOk (go.MapType F go.bool) #m

/-- An `atomic.Value` whose field is the interface `i`, a printable value `t` when it is read below
an unexported field, is the printable value `{t}`. -/
theorem holds_atomicValue (i : GoInterface) (t : Tree) (R : IProp GF)
    (h : HoldsTree (W64 32) go.any ⟨GoInterface, i⟩ t R) :
    ∃ R', (R' ⊣⊢ R) ∧ HoldsTree (GF := GF) (W64 0) sync.atomic.Value.ty
      ⟨sync.atomic.Value, sync.atomic.Value.mk i⟩ (.struct [t]) R' := by
  haveI : go.NotLayoutModelled sync.atomic.Value.ty := ⟨(noMethodType_atomicValue (GF := GF)).2.1⟩
  have hseen : go.fieldSeen sync.atomic.Value.ty (go.field_decl.FieldDecl go!"v" go.any) = true := by
    unfold sync.atomic.Value.ty; decide
  let X : GoVal (GF := GF) go.any := ⟨GoInterface, i⟩
  let l : List (FieldTree (GF := GF)) := [⟨go.field_decl.FieldDecl go!"v" go.any, false, X, t, R⟩]
  have hfs : sync.atomic.Value.fields = l.map (·.decl) := by unfold sync.atomic.Value.fields; rfl
  have hu : _root_.Perennial.underlying sync.atomic.Value.ty =
    go.StructType sync.atomic.Value.fields := go.is_underlying
  have hua : _root_.Perennial.underlying go.any = go.any := go.is_underlying
  refine ⟨iprop([∗list] f ∈ l, f.R), ?_, HoldsTree.struct (S := sync.atomic.Value.ty)
    (fs := sync.atomic.Value.fields) (sync.atomic.Value.mk i) 2 l
    (fun _ => (noMethodType_atomicValue (GF := GF)).2.2) hfs ?_ ?_ ?_ ?_ ?_⟩
  · exact BigSepL.bigSepL_singleton
  · rw [hfs]; show 1 < 2 ^ 63; decide
  · have hd : reflect.directIfaceN 1 go.any = some false := by
      rw [reflect.directIfaceN, show go.layoutModelled go.any = false from rfl, hua]
      rfl
    rw [reflect.directIfaceN, (noMethodType_atomicValue (GF := GF)).2.1, hu, hfs]
    simp [l, go.fieldDeclType, hd]
  · intro q dq
    rw [typedPointsto_unseal_eq, show typedPointstoDef (GF := GF) q (sync.atomic.Value.mk i) dq =
      iprop((structFieldRef sync.atomic.Value go!"v" q) ↦{dq} i ∗ True) from rfl]
    have hs : ((structFieldRef sync.atomic.Value go!"v" q) ↦{dq} i : IProp GF) ⊣⊢
        [∗list] f ∈ l, structFieldRef sync.atomic.Value (go.fieldDeclName f.decl) q ↦{dq} f.X.x :=
      (BigSepL.bigSepL_singleton (Φ := fun _ (f : FieldTree (GF := GF)) =>
        structFieldRef sync.atomic.Value (go.fieldDeclName f.decl) q ↦{dq} f.X.x)
        (x := ⟨go.field_decl.FieldDecl go!"v" go.any, false, X, t, R⟩)).symm
    constructor
    · iintro ⟨⟨Hv, -⟩, %hq⟩
      isplitr
      · ipureintro; exact hq
      iapply hs.1 $$ Hv
    · iintro ⟨%hq, H⟩
      isplitl
      · isplitl
        · iapply hs.2 $$ H
        · itrivial
      · ipureintro; exact hq
  · intro f hf
    obtain rfl := List.mem_singleton.1 hf
    exact ⟨(by decide : go.isBlankField go!"v" = false),
      (by decide : go.exportedName go!"v" = some false),
      hseen⟩
  · intro f hf
    obtain rfl := List.mem_singleton.1 hf
    rw [show fieldRo (W64 0) (go.field_decl.FieldDecl go!"v" go.any) false = W64 32 by decide]
    exact h

/-- `Sprintf(p + "%v", v)`, for `p` without a `%` and `v` an `atomic.Value` with the interface `i` in
it. -/
theorem Sprintf_atomicValue_of (wp_Sprintf : fmt.Sprintf.spec (GF := GF) (hG := hG))
    (p format : GoString) (hp : W8 37 ∉ p) (hf : format = p ++ go!"%v")
    (i : GoInterface) (t : Tree) (R : IProp GF) (sl : GoSlice) (dq : DFrac)
    (h : HoldsTree (W64 32) go.any ⟨GoInterface, i⟩ t R) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk i)] ∗ R }}
      (App (App (Val (@! fmt.Sprintf)) (Val #format)) (Val #sl))
    {{ RET #(p ++ (Tree.struct [t]).text);
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk i)] ∗ R }} := by
  obtain ⟨R', hR, h'⟩ := holds_atomicValue i t R h
  iintro %Φ ⟨#Hpkg, Hsl, HR⟩ HΦ
  iapply (wp_Sprintf format [.lit p, .dir none verb_v] sl
    [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk i)] [.tree (.struct [t]) ⟨GF, R'⟩] dq
    (by rw [hf]; simp only [encode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Piece.encode]; rfl) (.lit _ _ _ hp (.dir _ _ _ _ _ rfl .nil))) $$ [Hsl HR]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply BigSepL2.bigSepL2_singleton.2
    unfold isArg
    iexists sync.atomic.Value.ty, ⟨sync.atomic.Value, sync.atomic.Value.mk i⟩, R'
    isplitr
    · ipureintro
      refine ⟨rfl, (noMethodType_atomicValue (GF := GF)), ?_, h', rfl⟩
      rw [show _root_.Perennial.underlying sync.atomic.Value.ty =
        go.StructType sync.atomic.Value.fields from go.is_underlying]
      rfl
    iapply hR.2 $$ HR
  inext
  iintro %s ⟨Hsl, Ha, %hout⟩
  have hs : s = p ++ (Tree.struct [t]).text := by
    cases hout with | lit _ _ _ _ h1 => cases h1 with | dir _ _ _ _ _ _ _ h2 h3 =>
    cases h2; cases h3
    simp
  subst hs
  iapply HΦ
  iframe Hsl
  ihave Ha := BigSepL2.bigSepL2_singleton.1 $$ Ha
  iunfold isArg at Ha
  icases Ha with ⟨%T, %X, %R'', %Ha, HR⟩
  obtain rfl : R' = R'' := by have := Ha.2.2.2.2; cases this; rfl
  iapply hR.1 $$ HR

variable {F : go.GoType} [F ↓u go.string] [go.NotLayoutModelled F]

/-- A `map[F]bool` that is `E` is printed as its entries `l`, listed in the order of the keys. -/
theorem holds_stored (m : Loc) (dq : DFrac) (E : GMap GoString Bool) (l : List (GoString × Bool))
    (hsz : GMap.size E ≤ 2 ^ 62) (hl : ∀ k v, (k, v) ∈ l ↔ E !! k = some v)
    (hp : l.Pairwise fun a b => go.GoStringLt a.1 b.1) :
    ∃ R, (R ⊣⊢ reflect.ownMapOrNil m dq E) ∧ HoldsTree (GF := GF) (W64 32) go.any
      ⟨GoInterface, stored F m⟩ (.iface (.map (l.map fun e => (.str e.1, .bool e.2)))) R := by
  haveI : go.NotLayoutModelled (go.MapType F go.bool) := ⟨rfl⟩
  haveI : go.NotLayoutModelled go.any := ⟨rfl⟩
  haveI : go.NotLayoutModelled go.bool := ⟨by decide⟩
  have hub : _root_.Perennial.underlying go.bool = go.bool := go.is_underlying
  have hro : ∀ T, Quiet (W64 32) T := fun T h => absurd h (by decide)
  have hro' : ∀ T, Quiet (reflect.flagRo (W64 32)) T := fun T h => absurd h (by decide)
  have hro'' : ∀ T, Quiet (reflect.flagRo (reflect.flagRo (W64 32))) T :=
    fun T h => absurd h (by decide)
  let l' : List (EntryTree (GF := GF) GoString Bool) :=
    l.map fun e => ⟨e.1, e.2, .str e.1, .bool e.2, iprop(emp)⟩
  have hR : (iprop([∗list] e ∈ l', e.R) : IProp GF) ⊣⊢ emp := by
    clear hsz hl hp
    induction l with
    | nil => exact BigSepL.bigSepL_nil
    | cons e l ih => exact BigSepL.bigSepL_cons.trans (emp_sep.trans ih)
  have hM := HoldsTree.map (GF := GF) (ro := reflect.flagRo (W64 32)) (M := go.MapType F go.bool)
    (Kt := F) (Vt := go.bool) go.GoStringLt 1 1 false m dq E l' (hro' _) KeyOrder.str
    (by rw [hub]; exact kindOf_bool)
    (reflect.directIfaceN_of_kind (u := go.bool) 0 kindOf_bool (by omega) (by omega)) hsz
    (by
      intro k v
      rw [← hl k v]
      constructor
      · rintro ⟨e, he, rfl, rfl⟩
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact he'
      · intro h
        exact ⟨_, List.mem_map_of_mem h, rfl, rfl⟩)
    (by rw [List.pairwise_map]; exact hp)
    (by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact HoldsTree.str _ (hro'' _))
    (by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact HoldsTree.bool _ (hro'' _))
  rw [show l'.map (fun e => (e.keyTree, e.elemTree)) =
    l.map (fun e => (Tree.str e.1, Tree.bool e.2)) by simp [l', List.map_map, Function.comp_def]] at hM
  refine ⟨_, ?_, HoldsTree.iface (T := go.any) (stored F m) ⟨Loc, m⟩ _ _ rfl ?_ hM⟩
  · exact (sep_congr_right hR).trans sep_emp
  · rw [show _root_.Perennial.underlying (go.MapType F go.bool) = go.MapType F go.bool from
      go.is_underlying]
    rfl

end atomicValue

end fmt

end Perennial
