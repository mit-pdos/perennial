/-
The proof of `sync.mapCheckKey` (the Go model of `sync.Map`, `goose/model/overlay/sync/map.go`) at a
string key: its probe assignment into a fresh `map[any]any` compares the key with itself
(`map.insert`'s `InternalMapCheckKey`), which a string passes.
-/
module

public import Perennial.Spec.sync.mapCheckKey

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

attribute [local instance high] sync.mapStrKeys

theorem sync.mapCheckKey.wp_proof : sync.mapCheckKey.spec (GF := GF) (hG := hG) := by
  intro s
  haveI := sync.mapStrKey_safe (GF := GF) s
  wp_start
  wp_alloc key_ptr as Hk
  wp_apply (wp_map_make1 (K := GoInterface) (V := GoInterface) go.any go.any) as %mp Hmp
  wp_apply (wp_mapInsert go.any mp _ (sync.mapStrKey s) interface.nil) $$ [$Hmp] as Hmp
  iapply HΦ
  itrivial

end proof

end Perennial
