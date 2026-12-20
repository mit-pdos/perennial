/-
Shared definitions of the proofs of `sync.Map`, over its Go model (`goose/model/overlay/sync/map.go`): a
`Map` is `_ noCopy; _ [0]func(); root atomic.Pointer[mapRoot]`, its root allocated at its first use
(`mapGetRoot`) and never replaced but by `Clear`; a `mapRoot`'s `head` points to an immutable list of
entries, newest first, each a key with its value or a deletion (a tombstone), published once by the
compare-and-swap of `head` that pushes it. This module:

* restates the generated `TypedPointsto` instances of `Map`, `mapRoot` and `mapEntry` (and the field
  accesses), the generated definitions word for word, without `sync`'s package `Assumptions`, of high
  priority, so that `ownMap` and `ownMap_zero` are stated without that binder (a client's invariant
  holding `ownMap` needs no package fact);
* defines the map's ownership at string keys, `ownMap m M` (the map at `m` holds the string keys'
  values `M`): `root`'s full `ownPointer` at `nil` while the map is unused (its contents empty), or,
  once set, its persistent `ownPointer` (the model's `Clear`, the only other writer of `root`, has no
  spec) with the whole of the root's `head` and the persistent points-tos of the list from it, which
  denotes `M`;
* proves its laws (`ownMap_timeless`, `ownMap_zero`, `ownMap_root`) and the atomic steps the methods'
  proofs take under the caller's atomic update: installing the root (`mapAU_root_cas`), loading
  `head` (`mapAU_head_load_abort`, `mapAU_head_load_commit`) and pushing an entry (`mapAU_head_cas`).

The ownership is timeless (an `ownPointer`, persistent points-tos): a client may keep it in an invariant.
A mutex and a Go map would not give that (a lock's ownership holds an invariant).
-/
module

public import Perennial.GeneratedProof.sync
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace sync.mapDefs

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

attribute [local instance] go.tagged_internal_inst

/-- `mapEntry`'s typed points-to: the generated `sync.mapEntry.mapEntry_typed_pointsto`, word for word,
without `sync`'s `Assumptions`. -/
instance (priority := high) mapEntry_typed_pointsto :
    TypedPointsto (GF := GF) sync.mapEntry where
  typedPointstoDef l v dq := iprop(
    "key" ∷ typedPointsto (structFieldRef sync.mapEntry go!"key" l) v.key' dq ∗
    "value" ∷ typedPointsto (structFieldRef sync.mapEntry go!"value" l) v.value' dq ∗
    "deleted" ∷ typedPointsto (structFieldRef sync.mapEntry go!"deleted" l) v.deleted' dq ∗
    "next" ∷ typedPointsto (structFieldRef sync.mapEntry go!"next" l) v.next' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- `mapRoot`'s typed points-to: the generated `sync.mapRoot.mapRoot_typed_pointsto`, word for word,
without `sync`'s `Assumptions`. -/
instance (priority := high) mapRoot_typed_pointsto :
    TypedPointsto (GF := GF) sync.mapRoot where
  typedPointstoDef l v dq := iprop(
    "head" ∷ typedPointsto (structFieldRef sync.mapRoot go!"head" l) v.head' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- `Map`'s typed points-to: the generated `sync.Map.Map_typed_pointsto`, word for word, without `sync`'s
`Assumptions`. -/
instance (priority := high) Map_typed_pointsto :
    TypedPointsto (GF := GF) sync.Map where
  typedPointstoDef l v dq := iprop(
    "«_#0»" ∷ typedPointsto (structFieldRef sync.Map go!"_#0" l) v.«_#0'» dq ∗
    "«_#1»" ∷ typedPointsto (structFieldRef sync.Map go!"_#1" l) v.«_#1'» dq ∗
    "root" ∷ typedPointsto (structFieldRef sync.Map go!"root" l) v.root' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

variable [package_sem' : sync.Assumptions]

instance (priority := high) mapEntry_into_val_typed :
    IntoValTypedUnderlying (GF := GF) sync.mapEntry sync.mapEntry.underlying := by
  solve_into_val_typed_struct

instance (priority := high) mapRoot_into_val_typed :
    IntoValTypedUnderlying (GF := GF) sync.mapRoot sync.mapRoot.underlying := by
  solve_into_val_typed_struct

instance (priority := high) Map_into_val_typed :
    IntoValTypedUnderlying (GF := GF) sync.Map sync.Map.underlying := by
  solve_into_val_typed_struct

instance (priority := high) mapEntry_access_load_key (l : Loc) (v : sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef sync.mapEntry go!"key" l) v.key' dq)
      (typedPointsto (structFieldRef sync.mapEntry go!"key" l) v.key' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) mapEntry_access_load_value (l : Loc) (v : sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef sync.mapEntry go!"value" l) v.value' dq)
      (typedPointsto (structFieldRef sync.mapEntry go!"value" l) v.value' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) mapEntry_access_load_deleted (l : Loc) (v : sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef sync.mapEntry go!"deleted" l) v.deleted' dq)
      (typedPointsto (structFieldRef sync.mapEntry go!"deleted" l) v.deleted' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) mapEntry_access_load_next (l : Loc) (v : sync.mapEntry) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef sync.mapEntry go!"next" l) v.next' dq)
      (typedPointsto (structFieldRef sync.mapEntry go!"next" l) v.next' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) mapRoot_access_load_head (l : Loc) (v : sync.mapRoot) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef sync.mapRoot go!"head" l) v.head' dq)
      (typedPointsto (structFieldRef sync.mapRoot go!"head" l) v.head' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) Map_access_load_root (l : Loc) (v : sync.Map) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef sync.Map go!"root" l) v.root' dq)
      (typedPointsto (structFieldRef sync.Map go!"root" l) v.root' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

end def_

end sync.mapDefs

/-! ## The map's contents -/

/-- A string key as the interface value `sync.Map` stores it (`any(k)`, `k` a `string`). -/
abbrev sync.mapStrKey [GooseExts] [GoGlobalContext] (k : GoString) : GoInterface :=
  interface.mkOk go.string #k

section ent
variable [GooseExts] [GoGlobalContext]

/-- An entry of the model's list, abstractly: its key (a string, stored as `mapStrKey key`), its value and
whether it is a deletion. -/
structure sync.MapEnt where
  key : GoString
  value : GoInterface
  deleted : Bool

/-- The contents a list of entries denotes, newest first: each entry sets or deletes its key over the
older ones. -/
def sync.mapDenote : List sync.MapEnt → GMap GoString GoInterface
  | [] => ∅
  | e :: es => if e.deleted then (sync.mapDenote es).delete e.key
      else (sync.mapDenote es).insert e.key e.value

theorem sync.mapDenote_lookup (e : sync.MapEnt) (es : List sync.MapEnt) (k : GoString) :
    sync.mapDenote (e :: es) !! k =
      if e.key = k then (if e.deleted then none else some e.value) else sync.mapDenote es !! k := by
  simp only [sync.mapDenote]
  by_cases hk : e.key = k
  · subst hk
    cases e.deleted <;> simp
  · cases e.deleted <;> simp [hk]

/-- The model's entry value of `e`, its next pointer `nx`. -/
def sync.mapEntVal (e : sync.MapEnt) (nx : Loc) : sync.mapEntry :=
  { key' := sync.mapStrKey e.key, value' := e.value, deleted' := e.deleted, next' := nx }

end ent

section list
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The list of entries from `h` is `es`: each entry's persistent points-to (entries are never written
after they are published), `nil` at the end. -/
def sync.mapList : Loc → List sync.MapEnt → IProp GF
  | h, [] => iprop(⌜h = null⌝)
  | h, e :: es => iprop(∃ nx, typedPointsto h (sync.mapEntVal e nx) DFrac.discard ∗ sync.mapList nx es)

instance sync.mapList_persistent (h : Loc) (es : List sync.MapEnt) :
    Persistent (sync.mapList (GF := GF) h es) := by
  induction es generalizing h with
  | nil => unfold sync.mapList; infer_instance
  | cons e es ih => unfold sync.mapList; infer_instance

instance sync.mapList_timeless (h : Loc) (es : List sync.MapEnt) :
    Timeless (sync.mapList (GF := GF) h es) := by
  induction es generalizing h with
  | nil => unfold sync.mapList; infer_instance
  | cons e es ih => unfold sync.mapList; infer_instance

theorem sync.mapList_cons (h nx : Loc) (e : sync.MapEnt) (es : List sync.MapEnt) :
    typedPointsto h (sync.mapEntVal e nx) DFrac.discard ∗ sync.mapList (GF := GF) nx es ⊢
      sync.mapList h (e :: es) := by
  iintro ⟨He, Hl⟩
  rw [sync.mapList.eq_2]
  iexists nx
  isplitl [He]
  · iexact He
  · iexact Hl

end list

/-! ## String keys in the model's Go maps -/

/-- The keys a string-keyed `Map`'s model compares: strings, in interfaces. -/
@[reducible] def sync.mapStrKeys [GooseExts] [GoGlobalContext] : MapKeys GoInterface :=
  ⟨fun i => ∃ s, i = sync.mapStrKey s⟩

section strkeys
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

include sem in
theorem sync.mapStrKey_inj (s s' : GoString) : sync.mapStrKey s = sync.mapStrKey s' ↔ s = s' := by
  constructor
  · intro h
    rw [interface_mkOk_inj] at h
    exact go.intoVal_inj h.2
  · rintro rfl; rfl

/-- `any(s) == any(s')` is `s = s'`. -/
theorem sync.wp_mapStrKey_eq (s s' : GoString) (st : Stuckness) (E : CoPset) (Φ : val → IProp GF) :
    Φ #(decide (s = s')) ⊢
      WP (App (Val (GoInstruction (GoOp GoEquals go.any)))
        (Val (PairV #(sync.mapStrKey s) #(sync.mapStrKey s')))) @ st; E {{ Φ }} := by
  iintro HΦ
  wp_auto
  iapply HΦ

attribute [local instance high] sync.mapStrKeys

/-- A string key is a safe key of a Go map of string keys. -/
theorem sync.mapStrKey_safe (s : GoString) : SafeMapKey (GF := GF) go.any (sync.mapStrKey s) where
  key_ok := ⟨s, rfl⟩
  wp_go_eq_map_key k' hk' st E Φ := by
    obtain ⟨s', rfl⟩ := hk'
    have hd : decide (sync.mapStrKey s = sync.mapStrKey s') = decide (s = s') :=
      decide_eq_decide.mpr (sync.mapStrKey_inj (sem := sem) s s')
    rw [hd]
    exact sync.wp_mapStrKey_eq s s' st E Φ

end strkeys

/-! ## The map's ownership -/

section own
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `root`'s location in the `Map` at `m`. -/
abbrev sync.mapRootRef [GoLocalContext] [GoSemanticsFunctions] (m : Loc) : Loc :=
  structFieldRef sync.Map go!"root" m

/-- `head`'s location in the `mapRoot` at `r`. -/
abbrev sync.mapHeadRef [GoLocalContext] [GoSemanticsFunctions] (r : Loc) : Loc :=
  structFieldRef sync.mapRoot go!"head" r

/-- The root at `r` holds the contents `M`: the whole of its `head`, pointing to a list of entries that
denotes `M`. -/
def sync.ownMapRoot (r : Loc) (M : GMap GoString GoInterface) : IProp GF :=
  iprop(∃ (h : Loc) (es : List sync.MapEnt),
    sync.atomic.ownPointer (GF := GF) (T' := sync.mapEntry) (sync.mapHeadRef r) (DFrac.own 1) h ∗
    sync.mapList h es ∗ ⌜sync.mapDenote es = M⌝)

/-- **The `Map` at `m` holds the string keys' values `M`** (exclusive): either it is unused (`root` is
`nil`, owned whole) and empty, or its root `r` is set (`root`'s persistent points-to: the root is never
replaced but by `Clear`, which has no spec) and holds `M`. Its keys are those stored as `mapStrKey k`; a
map that is only ever used with string keys is described entirely. -/
def sync.ownMap (m : Loc) (M : GMap GoString GoInterface) : IProp GF :=
  iprop((sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) (DFrac.own 1) null ∗
      ⌜M = ∅⌝) ∨
    (∃ r : Loc, ⌜r ≠ null⌝ ∗
      sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) DFrac.discard r ∗
      sync.ownMapRoot r M))

instance sync.ownMap_timeless (m : Loc) (M : GMap GoString GoInterface) :
    Timeless (sync.ownMap (GF := GF) (hG := hG) m M) := by
  unfold sync.ownMap sync.ownMapRoot; infer_instance

/-- **A zero `Map`** (Go's `var m sync.Map`, or the field of a zeroed struct) **is an empty map**: its
`root` is `nil`. Go documents "The zero Map is empty and ready for use" (`sync/map.go:25`). The whole
points-to is consumed. -/
theorem sync.ownMap_zero (m : Loc) :
    ⊢ typedPointsto (GF := GF) m (zero_val sync.Map) (DFrac.own 1) ==∗ sync.ownMap (hG := hG) m ∅ := by
  iintro Hm
  iStructNamed Hm
  imodintro
  unfold sync.ownMap
  ileft
  rw [sync.atomic.ownPointer_unseal]
  unfold sync.atomic.ownPointerDef
  isplitl [root]
  · iexact root
  ipureintro; rfl

/-- Once the root `r` is known (`root`'s persistent points-to), the map's ownership is the root's. -/
theorem sync.ownMap_root (m r : Loc) (M : GMap GoString GoInterface) (hr : r ≠ null) :
    sync.ownMap (hG := hG) m M ∗
        sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) DFrac.discard r ⊢
      sync.ownMapRoot r M ∗ (∀ M', sync.ownMapRoot r M' -∗ sync.ownMap (hG := hG) m M') := by
  iintro ⟨Hown, #Hr⟩
  unfold sync.ownMap
  icases Hown with (⟨Hp, %HM⟩ | ⟨%r', %Hr', #Hr2, Ho⟩)
  · icombine Hp Hr gives %Heq
    exact absurd Heq.symm hr
  · icombine Hr Hr2 gives %Heq
    subst Heq
    iframe Ho
    iintro %M' Ho
    iright
    iexists r
    isplitr
    · ipureintro; exact Hr'
    iframe Hr Ho

end own

/-! ## The atomic steps under a method's atomic update -/

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `mapGetRoot`'s compare-and-swap of `root` from `nil` to a new root `nr` (its `head` `nil`, owned whole),
under a method's atomic update (`f` its change to the contents, `Q M` what it gives at its linearization
point), which does not commit: if `root` is `nil`, `nr` becomes the map's root (the contents empty);
otherwise the root already set is learnt. -/
theorem sync.mapAU_root_cas (m nr : Loc) (f : GMap GoString GoInterface → GMap GoString GoInterface)
    (Q : GMap GoString GoInterface → IProp GF) (Ψ : Loc → IProp GF) (hnr : nr ≠ null) :
    ⊢ iprop(AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗
      typedPointsto (GF := GF) (sync.mapHeadRef nr) (zero_val (sync.atomic.Pointer sync.mapEntry))
        (DFrac.own 1) -∗
      (∀ v : Loc, ⌜(if v = null then nr else v) ≠ null⌝ -∗
        sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) DFrac.discard
          (if v = null then nr else v) -∗
        iprop(AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗ Ψ v) -∗
      |={⊤,∅}=> ▷ ∃ (v : Loc) (dq : DFrac),
        sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) dq v ∗
        ⌜dq = if v = null then DFrac.own 1 else dq⌝ ∗
        (sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) dq
          (if v = null then nr else v) ={∅,⊤}=∗ Ψ v) := by
  iintro HAU Hhead HΨ
  ihave Hacc := aupd_aacc $$ HAU
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%M, Hown, Hcl⟩
  irevert Hown
  dsimp only [Std.Tele.app]
  iintro Hown
  icases Hcl with ⟨Hab, -⟩
  unfold sync.ownMap
  icases Hown with (⟨Hp, %HM⟩ | ⟨%r, %Hr, #Hr, Ho⟩)
  · imodintro
    inext
    iexists null, DFrac.own 1
    iframe Hp
    isplitr
    · ipureintro; simp
    iintro Hp
    simp only [↓reduceIte]
    ipersist Hp
    imod Hab $$ [Hhead] with HAU
    · iright
      iexists nr
      isplitr
      · ipureintro; exact hnr
      iframe Hp
      unfold sync.ownMapRoot
      iexists null, []
      rw [sync.atomic.ownPointer_unseal]
      unfold sync.atomic.ownPointerDef
      isplitl [Hhead]
      · iexact Hhead
      unfold sync.mapList
      isplitl []
      · ipureintro; rfl
      ipureintro; subst HM; rfl
    imodintro
    iapply HΨ $$ %null
    · ipureintro; simp only [↓reduceIte]; exact hnr
    · simp only [↓reduceIte]; iexact Hp
    iexact HAU
  · imodintro
    inext
    iexists r, DFrac.discard
    iframe Hr
    isplitr
    · ipureintro; simp [Hr]
    iintro -
    imod Hab $$ [Ho] with HAU
    · iright
      iexists r
      isplitr
      · ipureintro; exact Hr
      iframe Hr Ho
    imodintro
    iapply HΨ $$ %r
    · ipureintro; simp only [Hr, ↓reduceIte]; exact Hr
    · simp only [Hr, ↓reduceIte]; iexact Hr
    iexact HAU

/-- A load of the root `r`'s `head` under a method's atomic update, which does not commit. -/
theorem sync.mapAU_head_load_abort (m r : Loc) (f : GMap GoString GoInterface → GMap GoString GoInterface)
    (Q : GMap GoString GoInterface → IProp GF) (Ψ : Loc → IProp GF) (hr : r ≠ null) :
    ⊢ sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) DFrac.discard r -∗
      iprop(AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗
      (∀ h : Loc, iprop(AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗ Ψ h) -∗
      |={⊤,∅}=> ▷ ∃ v : Loc,
        sync.atomic.ownPointer (GF := GF) (T' := sync.mapEntry) (sync.mapHeadRef r) (DFrac.own 1) v ∗
        (sync.atomic.ownPointer (GF := GF) (T' := sync.mapEntry) (sync.mapHeadRef r) (DFrac.own 1) v
          ={∅,⊤}=∗ Ψ v) := by
  iintro #Hr HAU HΨ
  ihave Hacc := aupd_aacc $$ HAU
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%M, Hown, Hcl⟩
  irevert Hown
  dsimp only [Std.Tele.app]
  iintro Hown
  icases Hcl with ⟨Hab, -⟩
  icases sync.ownMap_root m r M hr $$ [$Hown $Hr] with ⟨Ho, Hback⟩
  unfold sync.ownMapRoot
  icases Ho with ⟨%h, %es, Hp, #Hl, %Hd⟩
  imodintro
  inext
  iexists h
  iframe Hp
  iintro Hp
  imod Hab $$ [Hback Hp] with HAU
  · iapply Hback
    iexists h, es
    iframe Hp Hl
    ipureintro; exact Hd
  imodintro
  iapply HΨ $$ HAU

/-- A load of the root `r`'s `head` under the atomic update of a method that changes nothing, which
commits there: the contents are those of the list loaded. -/
theorem sync.mapAU_head_load_commit (m r : Loc) (Q : GMap GoString GoInterface → IProp GF)
    (Ψ : Loc → IProp GF) (hr : r ≠ null) :
    ⊢ sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) DFrac.discard r -∗
      iprop(AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m M, COMM Q M }>) -∗
      (∀ (h : Loc) (es : List sync.MapEnt), sync.mapList h es -∗ Q (sync.mapDenote es) -∗ Ψ h) -∗
      |={⊤,∅}=> ▷ ∃ v : Loc,
        sync.atomic.ownPointer (GF := GF) (T' := sync.mapEntry) (sync.mapHeadRef r) (DFrac.own 1) v ∗
        (sync.atomic.ownPointer (GF := GF) (T' := sync.mapEntry) (sync.mapHeadRef r) (DFrac.own 1) v
          ={∅,⊤}=∗ Ψ v) := by
  iintro #Hr HAU HΨ
  ihave Hacc := aupd_aacc $$ HAU
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%M, Hown, Hcl⟩
  irevert Hown
  dsimp only [Std.Tele.app]
  iintro Hown
  icases Hcl with ⟨-, Hco⟩
  isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hco
  icases sync.ownMap_root m r M hr $$ [$Hown $Hr] with ⟨Ho, Hback⟩
  unfold sync.ownMapRoot
  icases Ho with ⟨%h, %es, Hp, #Hl, %Hd⟩
  imodintro
  inext
  iexists h
  iframe Hp
  iintro Hp
  imod Hco $$ [Hback Hp] with HQ
  · iapply Hback
    iexists h, es
    iframe Hp Hl
    ipureintro; exact Hd
  imodintro
  subst Hd
  iapply HΨ $$ Hl HQ

/-- A compare-and-swap of the root `r`'s `head` from `h` to a new entry `nl` over `h`, under a method's
atomic update whose change to the contents is the entry's (`hf`): if `head` is still `h`, the update
commits; otherwise it does not, and comes back. -/
theorem sync.mapAU_head_cas (m r h nl : Loc) (e : sync.MapEnt)
    (f : GMap GoString GoInterface → GMap GoString GoInterface)
    (hf : ∀ es, sync.mapDenote (e :: es) = f (sync.mapDenote es))
    (Q : GMap GoString GoInterface → IProp GF) (Ψ : Loc → IProp GF) (hr : r ≠ null) :
    ⊢ sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) DFrac.discard r -∗
      iprop(AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗
      typedPointsto nl (sync.mapEntVal e h) DFrac.discard -∗
      (∀ M, Q M -∗ Ψ h) -∗
      (iprop(AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗ ∀ v : Loc, ⌜v ≠ h⌝ -∗ Ψ v) -∗
      |={⊤,∅}=> ▷ ∃ (v : Loc) (dq : DFrac),
        sync.atomic.ownPointer (GF := GF) (T' := sync.mapEntry) (sync.mapHeadRef r) dq v ∗
        ⌜dq = if v = h then DFrac.own 1 else dq⌝ ∗
        (sync.atomic.ownPointer (GF := GF) (T' := sync.mapEntry) (sync.mapHeadRef r) dq
          (if v = h then nl else v) ={∅,⊤}=∗ Ψ v) := by
  iintro #Hr HAU #Hnl Hok Hfail
  ihave Hacc := aupd_aacc $$ HAU
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%M, Hown, Hcl⟩
  irevert Hown
  dsimp only [Std.Tele.app]
  iintro Hown
  icases sync.ownMap_root m r M hr $$ [$Hown $Hr] with ⟨Ho, Hback⟩
  unfold sync.ownMapRoot
  icases Ho with ⟨%h', %es, Hp, #Hl, %Hd⟩
  imodintro
  inext
  iexists h', DFrac.own 1
  iframe Hp
  isplitr
  · ipureintro; split <;> rfl
  iintro Hp
  by_cases hh : h' = h
  · subst hh
    simp only [↓reduceIte]
    icases Hcl with ⟨-, Hco⟩
    isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hco
    imod Hco $$ [Hback Hp] with HQ
    · iapply Hback
      iexists nl, e :: es
      iframe Hp
      isplitl []
      · iapply sync.mapList_cons
        isplitl []
        · iexact Hnl
        · iexact Hl
      ipureintro
      rw [hf, Hd]
    imodintro
    iapply Hok $$ HQ
  · simp only [hh, ↓reduceIte]
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ [Hback Hp] with HAU
    · iapply Hback
      iexists h', es
      iframe Hp Hl
      ipureintro; exact Hd
    imodintro
    iapply Hfail $$ HAU %h' %hh

end steps

end Perennial
