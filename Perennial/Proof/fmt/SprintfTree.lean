/-
`fmt`'s `%v` and `%+v` of one value printed by reflection: `Sprintf_tree_of`, what `Sprintf` returns,
from its spec (`Results` has the linked `fmt.wp_Sprintf_tree`), and `holds_mapStringSlice`, that a map
of string slices is such a value (`HoldsTree`).
-/
module

public import Perennial.Spec.fmt.Sprintf
public import Perennial.Proof.fmt.ValueTreeLemmas

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace fmt

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [fmt_sem : fmt.Assumptions]

/-- `Sprintf(p + "%v", x)`, or `%+v` if `plus`, for `p` without a `%` and `x` a value of the type `T`
that `fmt` prints by reflection as the tree `t`. -/
theorem Sprintf_tree_of (wp_Sprintf : fmt.Sprintf.spec (GF := GF) (hG := hG)) (plus : Bool)
    (p format : GoString) (hp : W8 37 ∉ p) (hf : format = p ++ if plus then go!"%+v" else go!"%v")
    {T : go.GoType} (X : GoVal (GF := GF) T) (t : Tree) (R : IProp GF) (sl : GoSlice) (dq : DFrac)
    (hT : NoMethodType T) (hi : go.isInterfaceType (_root_.Perennial.underlying T) = false)
    (hat : t.At 0) (h : HoldsTree (W64 0) T X t R) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦*{dq} [interface.mkOk T #X.x] ∗ R }}
      (App (App (Val (@! fmt.Sprintf)) (Val #format)) (Val #sl))
    {{ RET #(p ++ t.textV plus); sl ↦*{dq} [interface.mkOk T #X.x] ∗ R }} := by
  iintro %Φ ⟨#Hpkg, Hsl, HR⟩ HΦ
  iapply (wp_Sprintf format [.lit p, if plus then .plusv else .dir none verb_v] sl
    [interface.mkOk T #X.x] [.tree t ⟨GF, R⟩] dq
    (by
      rw [hf]
      cases plus <;>
      simp only [encode, List.flatMap_cons, List.flatMap_nil, List.append_nil, Piece.encode,
        Bool.false_eq_true, ↓reduceIte] <;> rfl)
    (by
      refine .lit _ _ _ hp ?_
      cases plus
      · exact .dir _ _ _ _ _ rfl .nil
      · exact .plusv _ _ _ rfl .nil)) $$ [Hsl HR]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply BigSepL2.bigSepL2_singleton.2
    unfold isArg
    iexists T, X, R
    iframe HR
    ipureintro
    exact ⟨rfl, hT, hi, hat, h, rfl⟩
  inext
  iintro %s ⟨Hsl, Ha, %hout⟩
  have hs : s = p ++ t.textV plus := by
    cases hout with | lit _ _ _ _ h1 =>
    cases plus
    · cases h1 with | dir _ _ _ _ _ _ _ h2 h3 => cases h2; cases h3; simp
    · cases h1 with | plusv _ _ _ _ _ h2 h3 => cases h2; cases h3; simp
  subst hs
  iapply HΦ
  iframe Hsl
  ihave Ha := BigSepL2.bigSepL2_singleton.1 $$ Ha
  iunfold isArg at Ha
  icases Ha with ⟨%T', %X', %R', %Ha, HR⟩
  obtain rfl : R = R' := by have := Ha.2.2.2.2.2; cases this; rfl
  iexact HR

/-- A `map[string][]string`, or a type defined as one (gRPC's `metadata.MD`), without formatting
methods, is printed as its entries `l`: a key, its slice and the slice's contents, listed in the order
of the keys. The printing reads the map and the slices (at any fraction). -/
theorem holds_mapStringSlice {M : go.GoType} [M ↓u go.MapType go.string (go.SliceType go.string)]
    [go.NotLayoutModelled M] (hM : NoFormatMethods M) (m : Loc) (dq dqs : DFrac)
    (E : GMap GoString GoSlice) (l : List (GoString × GoSlice × List GoString))
    (hsz : GMap.size E ≤ 2 ^ 62)
    (hl : ∀ k s, (∃ e ∈ l, e.1 = k ∧ e.2.1 = s) ↔ E !! k = some s)
    (hp : l.Pairwise fun a b => go.GoStringLt a.1 b.1) :
    ∃ R, (R ⊣⊢ reflect.ownMapOrNil m dq E ∗ [∗list] e ∈ l, e.2.1 ↦*{dqs} e.2.2) ∧
      HoldsTree (GF := GF) (W64 0) M ⟨Loc, m⟩
        (.map (l.map fun e => (.str e.1, .slice (e.2.2.map .str)))) R := by
  haveI : go.NotLayoutModelled go.string := ⟨by decide⟩
  haveI : go.NotLayoutModelled (go.SliceType go.string) := ⟨rfl⟩
  have hstr : NoFormatMethods go.string := ⟨by go_type_set, by go_type_set, by go_type_set⟩
  have hslice : NoFormatMethods (go.SliceType go.string) :=
    ⟨by go_type_set, by go_type_set, by go_type_set⟩
  have hus : _root_.Perennial.underlying (go.SliceType go.string) = go.SliceType go.string :=
    go.is_underlying
  have hro : reflect.flagRo (W64 0) = W64 0 := by decide
  -- the elements of a slice, which read nothing more
  let es (xs : List GoString) : List (ElemTree (GF := GF) GoString) :=
    xs.map fun x => ⟨x, .str x, iprop(emp)⟩
  have hes : ∀ xs, (iprop([∗list] e ∈ es xs, e.R) : IProp GF) ⊣⊢ emp := by
    intro xs
    induction xs with
    | nil => exact BigSepL.bigSepL_nil
    | cons x xs ih => exact BigSepL.bigSepL_cons.trans (emp_sep.trans ih)
  have hS : ∀ (s : GoSlice) (xs : List GoString), HoldsTree (GF := GF) (W64 0)
      (go.SliceType go.string) ⟨GoSlice, s⟩ (.slice (xs.map .str))
      iprop(s ↦*{dqs} xs ∗ [∗list] e ∈ es xs, e.R) := by
    intro s xs
    have h := HoldsTree.slice (GF := GF) (S := go.SliceType go.string) (E := go.string) s dqs (es xs)
      hslice (by
        intro e he
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
        exact HoldsTree.str _ fun _ => hstr)
    have h1 : (es xs).map (·.tree) = xs.map .str := by simp [es, List.map_map, Function.comp_def]
    have h2 : (es xs).map (·.elem) = xs := by simp [es, List.map_map, Function.comp_def]
    rw [h1, h2] at h
    exact h
  let l' : List (EntryTree (GF := GF) GoString GoSlice) := l.map fun e =>
    ⟨e.1, e.2.1, .str e.1, .slice (e.2.2.map .str), iprop(e.2.1 ↦*{dqs} e.2.2 ∗ [∗list] x ∈ es e.2.2, x.R)⟩
  have hR : (iprop([∗list] e ∈ l', e.R) : IProp GF) ⊣⊢ [∗list] e ∈ l, e.2.1 ↦*{dqs} e.2.2 := by
    clear hsz hl hp
    induction l with
    | nil => exact BigSepL.bigSepL_nil.trans BigSepL.bigSepL_nil.symm
    | cons e l ih =>
      exact BigSepL.bigSepL_cons.trans ((sep_congr ((sep_congr_right (hes _)).trans sep_emp) ih).trans
        (BigSepL.bigSepL_cons (Φ := fun _ (e : GoString × GoSlice × List GoString) =>
          (e.2.1 ↦*{dqs} e.2.2 : IProp GF))).symm)
  have h := HoldsTree.map (GF := GF) (ro := W64 0) (M := M) (Kt := go.string)
    (Vt := go.SliceType go.string) go.GoStringLt 23 1 false m dq E l' (fun _ => hM) KeyOrder.str
    (by rw [hus]; rfl)
    (reflect.directIfaceN_of_kind (u := go.SliceType go.string) 0 (k := 23) rfl (by omega) (by omega))
    hsz
    (by
      intro k v
      rw [← hl k v]
      constructor
      · rintro ⟨e, he, rfl, rfl⟩
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact ⟨e', he', rfl, rfl⟩
      · rintro ⟨e, he, rfl, rfl⟩
        exact ⟨_, List.mem_map_of_mem he, rfl, rfl⟩)
    (by rw [List.pairwise_map]; exact hp)
    (by
      intro e he
      obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
      exact HoldsTree.str _ fun _ => hstr)
    (by
      intro e he
      obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
      rw [hro]
      exact hS _ _)
  rw [show l'.map (fun e => (e.keyTree, e.elemTree)) =
    l.map (fun e => (Tree.str e.1, Tree.slice (e.2.2.map .str))) by
      simp [l', List.map_map, Function.comp_def]] at h
  exact ⟨_, sep_congr_right hR, h⟩

end

end fmt

end Perennial
