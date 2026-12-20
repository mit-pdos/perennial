# Lock invariants

**Implementation aspect.** State shared by goroutines is only touched while
holding a `sync.Mutex`; the lock itself is implemented with atomics, a
semaphore, spinning and a starvation mode in which `Unlock` hands the lock
directly to a waiter.

**Technique.** A client-facing spec over an abstract predicate `isMutex γ m R`
(persistent) and `ownMutex γ m` (exclusive): `Lock` gives `ownMutex ∗ R`,
`Unlock` takes them back. Inside, the protected resource `R` sits in an
invariant together with the physical lock word: when the word says unlocked
(and no handoff is in transit), the invariant holds `tok γ.lk ∗ R`; acquiring
CASes the bit and takes both out. A direct handoff moves `R` through a "transit"
ghost flag (`ownHandoff`) instead of through the invariant.

## Lean (Perennial): the `sync.Mutex` proof

`Perennial/Proof/internal/sync/Base.lean` L267-282, L319-327:

```lean
def lockGhost (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) : IProp GF :=
  iprop("Htr" ∷ ghostVar γ.tr (1 : Qp).half tr ∗
    "%Hwf" ∷ ⌜lockWf v c tr⌝ ∗
    "Hwk" ∷ (if bW v then iprop(True) else tok γ.wk) ∗
    "Hslot" ∷ (if c = W32 1 ∧ bS v = false then tok γ.wk else iprop(True)) ∗
    "Hlk" ∷ (if tr then tok γ.lk else
      iprop(ghostVar γ.tr (1 : Qp).half false ∗
        (if bL v then iprop(True) else iprop(tok γ.lk ∗ R)))))

/-- The mutex's invariant over its `state` cell `s`. -/
abbrev lockInv (γ : LockNames) (s : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ (v c : w32) (tr : Bool),
    "Hs" ∷ s ↦ v ∗
    "Hc" ∷ ghostVar γ.sema (1 : Qp).half c ∗
    "Hg" ∷ lockGhost γ R v c tr)
...
def isLockDef (γ : LockNames) (m : Loc) (R : IProp GF) : IProp GF :=
  iprop("#Hsinv" ∷ inv semaN (semaInv (structFieldRef internal.sync.Mutex go!"sema" m) γ.sema) ∗
    "#Hinv" ∷ inv muN (lockInv γ (structFieldRef internal.sync.Mutex go!"state" m) R))
...
@[irreducible] def isLock (γ : LockNames) (m : Loc) (R : IProp GF) : IProp GF := isLockDef γ m R
theorem isLock_unseal : @isLock = @isLockDef := by funext; with_unfolding_all rfl

def ownLockDef (γ : LockNames) (_m : Loc) : IProp GF := tok γ.lk
```

- `isMutex γ m R` is `isLock` of the `sync.Mutex`'s `mu` field
  (`Perennial/Proof/sync/Base.lean` L61-64).
- `"Hlk"`: the lock bit `bL v` clear (and nothing in transit) means `tok γ.lk ∗ R`
  is in the invariant; the CAS that sets the bit takes them, and `tok γ.lk` *is*
  `ownLock`.
- `tr` (transit): in starvation mode the unlocker hands the lock to a waiter
  through the semaphore; while it does, the invariant holds only `tok γ.lk`,
  and `R` travels with the unlocker in `ownHandoff γ R` (L303) until the
  waiter takes it.
- `γ.wk` is the "woken" bit's token; `semaInv` keeps the semaphore count, half
  shared with `lockInv` so the two invariants agree on it.

The public specs, `Perennial/Spec/sync/Mutex__Lock.lean` and `Mutex__Unlock.lean`:

```lean
abbrev sync.Mutex.Lock.spec : Prop :=
  ∀ (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isMutex γ m R }}
      (App (Val (m @!! go.GoType.PointerType Mutex.ty @!! go!"Lock")) (Val #()))
    {{ RET #(); ownMutex γ m ∗ R }}
```

```lean
abbrev sync.Mutex.Unlock.spec : Prop :=
  ∀ (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isMutex γ m R ∗ ownMutex γ m ∗ ▷ R }}
      (App (Val (m @!! go.GoType.PointerType Mutex.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); True }}
```

Allocation: `init_Mutex` (`Perennial/Proof/sync/Base.lean` L94). A mutex owned
by one thread before being shared: `Perennial/Proof/sync/MutexOwned.lean`.
`RWMutex`, `Cond`, `WaitGroup`, `Once` are in `Perennial/Proof/sync/`
(`RWMutexDefs.lean`, `CondDefs.lean`, `WaitGroupDefs.lean`, `OnceDefs.lean`).
Client example: `isLockedStack` in `ghost-var-halves.md`.

## Lean (etcd-grove): several locks, one predicate

`Proof/go_etcd_io/etcd/server/v3/storage/backend/HooksLoeb.lean` L40-53 (etcd-grove `lean` `3bf9787267d`), excerpt:

```lean
    sync.isMutex (muOf t) (batchFree γ P W Pk b t Pr) ∗
    sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    sync.isMutex (cmuOf b) (cacheRes γ P b) ∗ cacheInv γ ∗ metricsInv b ∗
```

etcd's backend is described by the lock invariant of each of its mutexes
(the batch transaction's, the read transaction's `RWMutex` with a fractional
guard `q`, the cache's). The batch lock's resource takes a parameter `Pr` (the
"lock view"), a predicate over the bucket contents the client chooses, so a
caller can keep its own facts about the database under the lock.

## Rocq (Iris): the spin lock and the lock interface

`iris_heap_lang/lib/spin_lock.v` L26-32 (Iris mirror `9ef17a3`):
<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris_heap_lang/lib/spin_lock.v#L26-L32>

```coq
  Local Definition lock_inv (γ : gname) (l : loc) (R : iProp Σ) : iProp Σ :=
    ∃ b : bool, l ↦ #b ∗ if b then True else token γ ∗ R.

  Local Definition is_lock (γ : gname) (lk : val) (R : iProp Σ) : iProp Σ :=
    ∃ l: loc, ⌜lk = #l⌝ ∧ inv N (lock_inv γ l R).

  Local Definition locked (γ : gname) : iProp Σ := token γ.
```
