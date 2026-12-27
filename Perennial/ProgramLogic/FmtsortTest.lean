/-
The specs of `internal/fmtsort`'s `Sort` and `compare`, linked: used at a concrete type, a defined
map type `map[S]bool` with `S` a defined string type, and the axioms they depend on.
-/
module

public import Perennial.Proof.internal.fmtsort.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace FmtsortTest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

/-- `Sort` of a `map[S]bool`: the entries are in increasing order of their keys (no key twice). -/
theorem stringMap_Sort {M S : go.GoType} [M ↓u go.MapType S go.bool] [S ↓u go.string]
    [go.NotLayoutModelled M] [go.NotLayoutModelled S] [IntoValTyped (GF := GF) GoString S]
    (v : reflect.Value) (m : Loc) (dq dqm : DFrac) (E : GMap GoString Bool)
    (hsize : GMap.size E ≤ 2 ^ 62) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.fmtsort ∗ v.holds M dq m ∗
        reflect.ownMapOrNil m dqm E }}
      (App (Val (@! internal.fmtsort.«Sort»)) (Val #v))
    {{ (sl : GoSlice) (es : List (reflect.MapEntry GoString Bool reflect.Value)), RET #sl;
        ⌜(es.map (·.key)).Pairwise go.GoStringLt⌝ ∗ ⌜reflect.isEntries es E⌝ }} := by
  haveI : go.NotLayoutModelled go.bool := ⟨by decide⟩
  have hkb : go.kindOf go.bool = some 1 := by simp [go.kindOf, List.find?, go.bool]
  iintro %Φ Hpre HΦ
  wp_apply internal.fmtsort.wp_Sort_string (M := M) (Kt := S) (Vt := go.bool) 1 1 false v m dq dqm E
    (by rw [go.is_underlying (t := go.bool)]; exact hkb)
    (reflect.directIfaceN_of_kind (u := go.bool) 0 hkb (by decide) (by decide)) hsize
    $$ [$Hpre] as %sl %es ⟨-, -, %hes, %hs, -, -⟩
  iapply HΦ
  ipureintro
  refine ⟨?_, hes⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  have hn := hs i j es[i] es[j] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  refine Classical.byContradiction fun hn' => ?_
  have he := go.goStringLt_eq_of_not_lt hn' hn
  have hd := (List.pairwise_iff_getElem.1 hes.1) i j (by simpa using hi) (by simpa using hj) hij
  simp only [List.getElem_map] at hd
  exact hd he

end

/-- info: 'Perennial.internal.fmtsort.wp_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms internal.fmtsort.wp_compare

/-- info: 'Perennial.internal.fmtsort.wp_Sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms internal.fmtsort.wp_Sort

/-- info: 'Perennial.internal.fmtsort.wp_Sort_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms internal.fmtsort.wp_Sort_string

/-- info: 'Perennial.FmtsortTest.stringMap_Sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stringMap_Sort

end FmtsortTest
end Perennial
