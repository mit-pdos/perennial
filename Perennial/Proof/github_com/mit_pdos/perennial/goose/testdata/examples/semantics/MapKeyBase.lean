/-
Map operations at keys that the map points-to does not take (`map_keys.go`): `SafeMapKey` leaves out a
key that holds a `NaN`, or an interface holding an array or a struct. The maps are empty when the key is
used, so nothing is compared: an operation at such a key returns if the key's check does.
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Base
public import Perennial.Golang.Theory.Map

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

namespace github_com.mit_pdos.perennial.goose.testdata.examples.semantics

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `k` can be hashed as a key of type `kt`. -/
def KeyHashable (kt : go.GoType) (k : val) : Prop :=
  ∀ Φ : val → IProp GF, Φ #() ⊢ WP (App (Val (GoInstruction (InternalMapCheckKey kt))) (Val k)) {{ Φ }}

/-- The `map[kt]int` at `l` has the entries `es`. -/
def rawMap (l : Loc) (es : List map.Entry) : IProp GF :=
  heapPointsto l (DFrac.own 1) (map.mapV #(zero_val w64) es)

theorem wp_raw_make (kt : go.GoType) :
    {{ (True : IProp GF) }}
      (App (Val #(functions go.make1 [go.MapType kt go.int])) (Val #()))
    {{ (l : Loc), RET #l; rawMap l [] }} := by
  wp_start
  wp_call_auto
  wp_pures
  wp_apply (wp_alloc_untyped _ (map.mapV_not_panic _ _)) with %l Hl
  iapply HΦ
  unfold rawMap
  iexact Hl

theorem wp_raw_insert (kt : go.GoType) {K : Type} (l : Loc) (k : K) (v : w64) (hk : KeyHashable (GF := GF) kt #k) :
    {{ (rawMap l [] : IProp GF) }}
      (App (App (App (Val (map.insert kt)) (Val #l)) (Val #k)) (Val #v))
    {{ RET #(); rawMap l [⟨map.freshId #k [], #k, #v⟩] }} := by
  unfold rawMap
  iintro %Φ Hl HΦ
  wp_call
  wp_bind (App (Val (GoInstruction (InternalMapCheckKey kt))) (Val #k))
  iapply (hk _)
  wp_pures
  wp_apply (_internal_wp_untyped_read _ _ _ (map.mapV_not_panic _ _)) $$ Hl with Hl
  wp_pures
  simp only [map.insertExpr, List.nil_append]
  wp_apply (_internal_wp_untyped_store _ _ _ (map.mapV_not_panic _ _)) $$ Hl with Hl
  iapply HΦ $$ Hl

theorem wp_raw_lookup2 (kt : go.GoType) {K : Type} (l : Loc) (k : K) (hk : KeyHashable (GF := GF) kt #k) :
    {{ (rawMap l [] : IProp GF) }}
      (App (App (Val (map.lookup2 kt go.int)) (Val #l)) (Val #k))
    {{ RET (PairV #(zero_val w64) #false); rawMap l [] }} := by
  unfold rawMap
  iintro %Φ Hl HΦ
  ihave %Hnn := heapPointsto_non_null _ _ _ $$ Hl
  wp_call
  wp_bind (App (Val (GoInstruction (InternalMapCheckKey kt))) (Val #k))
  iapply (hk _)
  wp_pures
  rw [decide_eq_false (show ¬ l = map.nil from Hnn)]
  wp_pures
  wp_apply (_internal_wp_untyped_read _ _ _ (map.mapV_not_panic _ _)) $$ Hl with Hl
  wp_pures
  simp only [map.lookupExpr]
  wp_pures
  iapply HΦ $$ Hl

theorem wp_raw_delete (kt : go.GoType) {K : Type} (l : Loc) (k : K) (hk : KeyHashable (GF := GF) kt #k) :
    {{ (rawMap l [] : IProp GF) }}
      (App (App (Val #(functions go.delete [go.MapType kt go.int])) (Val #l)) (Val #k))
    {{ RET #(); rawMap l [] }} := by
  unfold rawMap
  iintro %Φ Hl HΦ
  ihave %Hnn := heapPointsto_non_null _ _ _ $$ Hl
  rw [func_unfold]
  wp_call
  wp_bind (App (Val (GoInstruction (InternalMapCheckKey kt))) (Val #k))
  iapply (hk _)
  wp_pures
  rw [decide_eq_false (show ¬ l = map.nil from Hnn)]
  wp_pures
  wp_apply (_internal_wp_untyped_read _ _ _ (map.mapV_not_panic _ _)) $$ Hl with Hl
  wp_pures
  simp only [map.deleteExpr]
  wp_apply (_internal_wp_untyped_store _ _ _ (map.mapV_not_panic _ _)) $$ Hl with Hl
  iapply HΦ $$ Hl

theorem wp_raw_len (kt : go.GoType) (l : Loc) (es : List map.Entry) (h : es.length < 2 ^ 63) :
    {{ (rawMap l es : IProp GF) }}
      (App (Val #(functions go.len [go.MapType kt go.int])) (Val #l))
    {{ RET #(W64 es.length); rawMap l es }} := by
  unfold rawMap
  iintro %Φ Hl HΦ
  ihave %Hnn := heapPointsto_non_null _ _ _ $$ Hl
  rw [func_unfold]
  wp_call
  rw [decide_eq_false (show ¬ l = map.nil from Hnn)]
  wp_pures
  wp_apply (_internal_wp_untyped_read _ _ _ (map.mapV_not_panic _ _)) $$ Hl with Hl
  wp_pures
  simp only [h, ite_true]
  wp_pures
  iapply HΦ $$ Hl

theorem wp_raw_len_nil (kt : go.GoType) (l : Loc) :
    {{ (rawMap l [] : IProp GF) }}
      (App (Val #(functions go.len [go.MapType kt go.int])) (Val #l))
    {{ RET #(W64 0); rawMap l [] }} := wp_raw_len kt l [] (by simp)

theorem wp_raw_len_one (kt : go.GoType) (l : Loc) (e : map.Entry) :
    {{ (rawMap l [e] : IProp GF) }}
      (App (Val #(functions go.len [go.MapType kt go.int])) (Val #l))
    {{ RET #(W64 1); rawMap l [e] }} := wp_raw_len kt l [e] (by simp)

/-- `name(nan, v)` returns `true`. -/
abbrev MapKeyFnOk (name : GoString) (nan : w64) (v : GoInterface) : Prop :=
  {{ (True : IProp GF) }} (App (App (Val (@! name)) (Val #nan)) (Val #v)) {{ RET #true; True }}

/-- `mapKeyInsertAny(k)` returns `true`. -/
abbrev MapKeyInsertAnyOk (k : GoInterface) : Prop :=
  {{ (True : IProp GF) }} (App (Val (@! mapKeyInsertAny)) (Val #k)) {{ RET #true; True }}

end wps

end github_com.mit_pdos.perennial.goose.testdata.examples.semantics

set_option hygiene false in
/-- Prove that a key can be hashed, by stepping its check. -/
macro "key_hashable" : tactic => `(tactic| (
  intro Φk
  iintro HΦk
  repeat (first
    | wp_auto
    | simp only [List.range, List.range.loop, List.foldr_cons, List.foldr_nil])
  iapply HΦk))

set_option hygiene false in
/-- One step of a function of `map_keys.go`: an operation on the map `Hm`, whose key can be hashed (by
stepping its check), or a step of `steps`. -/
macro "map_key_step" : tactic => `(tactic| first
  | (wp_apply (github_com.mit_pdos.perennial.goose.testdata.examples.semantics.wp_raw_make _) with %m Hm)
  | (wp_apply (github_com.mit_pdos.perennial.goose.testdata.examples.semantics.wp_raw_insert _ _ _ _ (by key_hashable)) $$ Hm with Hm)
  | (wp_apply (github_com.mit_pdos.perennial.goose.testdata.examples.semantics.wp_raw_lookup2 _ _ _ (by key_hashable)) $$ Hm with Hm)
  | (wp_apply (github_com.mit_pdos.perennial.goose.testdata.examples.semantics.wp_raw_delete _ _ _ (by key_hashable)) $$ Hm with Hm)
  | (wp_apply (github_com.mit_pdos.perennial.goose.testdata.examples.semantics.wp_raw_len_nil _ _) $$ Hm with Hm)
  | (wp_apply (github_com.mit_pdos.perennial.goose.testdata.examples.semantics.wp_raw_len_one _ _ _) $$ Hm with Hm)
  | wp_call_auto | wp_auto | wp_alloc_anon | go_type_set
  | simp only [List.range, List.range.loop, List.foldr_cons, List.foldr_nil])

set_option hygiene false in
/-- Prove that a function of `map_keys.go` returns `true`. -/
macro "map_key_fn" : tactic => `(tactic| (
  iintro %Φ - HΦ
  wp_func_call
  wp_call
  repeat map_key_step
  iapply HΦ
  itrivial))

end Perennial
