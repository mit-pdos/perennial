# Modular specs over abstract predicates; sealed APIs

**Implementation aspect.** A package's clients should depend on what its
operations guarantee, not on how its invariant is built: the invariant changes
as the proof evolves (or the implementation is replaced: a channel-based lock,
a mutex with starvation mode), and a client that unfolds it breaks, or proves
facts the package never promised.

**Technique.** Export abstract predicates (`isMutex γ m R` persistent,
`ownMutex γ m` exclusive; `isCommittedLogLb γ l`), the specs over them, and a
small set of laws (persistence, exclusivity, monotonicity, agreement); hide
the bodies. In Lean, seal a definition with `@[irreducible]` plus an `_unseal`
equation used only by the package's own proofs, or, across modules, with the
module system's `@[no_expose]` (clients see the name and type, never the body).
A client that needs another fact of a sealed predicate gets a new law, not an
unsealing. In Rocq, the same is `Local Definition …_def`, `seal`, `unseal`, or
a typeclass interface (Iris's `lock`) with instances.

## Lean (Perennial): `@[irreducible]` with an unsealing equation

`Perennial/Proof/internal/sync/Base.lean` L319-325:

```lean
def isLockDef (γ : LockNames) (m : Loc) (R : IProp GF) : IProp GF :=
  iprop("#Hsinv" ∷ inv semaN (semaInv (structFieldRef internal.sync.Mutex go!"sema" m) γ.sema) ∗
    "#Hinv" ∷ inv muN (lockInv γ (structFieldRef internal.sync.Mutex go!"state" m) R))
/-- The `internal/sync.Mutex` at `m`, with ghost names `γ`, is a lock protecting `R`
(sealed). -/
@[irreducible] def isLock (γ : LockNames) (m : Loc) (R : IProp GF) : IProp GF := isLockDef γ m R
theorem isLock_unseal : @isLock = @isLockDef := by funext; with_unfolding_all rfl
```

Convention documented in `docs/PERENNIAL_PROOF_REFERENCE.md` §1 "Sealing".
Other sealed predicates: `ownLock`, `isMutex`, `isOnce`, `isCond`, `isChan`,
`ownChan`, `isChanBag`, `isRWMutex`, `isWaitGroup`.

## Lean (etcd-grove): a package API with `@[no_expose]`

`Proof/go_etcd_io/raft/v3/InvNode.lean` L101-107 (etcd-grove `lean` `3bf9787267d`):

```lean
@[no_expose] def ownCommittedOps (γ : Cluster) (ops : List LogEntry) : IProp GF :=
  ApiImpl.ownCommittedOps γ ops

/-- **A lower bound of the committed log**, fillers included (persistent): the committed log extends
`l`. -/
@[no_expose] def isCommittedLogLb (γ : Cluster) (l : List LogEntry) : IProp GF :=
  ApiImpl.isCommittedLogLb γ l
```

`Spec/go_etcd_io/raft/v3/Api.lean` (header) is raft's API module: what a proof
outside raft may import, checked by `etc/api-check.py etc/api/raft.txt
--check`. Its header:

> **The laws** of the sealed predicates are theorems of `InvNode.lean` (e.g.
> `ownCommittedOps_lb_prefix`, `readCtx_commit`, `readStateOk_ctx`, `stepIn_intro`,
> `isReadyChan_recvAu`, `node.wp_readyRecv`); a client can prove nothing else of a sealed predicate.

The bodies live in `InvApi.lean` (`ApiImpl.isCommittedLogLb`, a
`monoListLbOwn` lower bound: `mono-lower-bounds.md`), which raft's own proofs
import with `import all`.

## Lean (etcd-grove): a proof takes linked lemmas as laws

`Proof/go_etcd_io/etcd/client/v3/ClientCallLaws.lean` (header):

> the statements of `ClientPutGet.lean`'s calls through `New`'s client
> (`client_Get_st`, `client_Put_st`, ...) and of `Results.lean`'s
> `client_range_any`, each as `<name>.law : Prop`, which a function's proof takes
> as a hypothesis instead of importing those linking modules

Each function's proof is a theorem `F.wp_proof (callee specs …) : F.spec`: it
assumes its callees' specs (and laws) as hypotheses, so it depends on their
statements only; a linking module discharges them.

## Rocq (Iris): an interface as a typeclass

`iris_heap_lang/lib/lock.v` L33-52 (Iris mirror `9ef17a3`):
<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris_heap_lang/lib/lock.v#L33-L52>

```coq
  is_lock `{!heapGS_gen hlc Σ} {L : lockG Σ} (γ: lock_name) (lock: val) (R: iProp Σ) : iProp Σ;
  locked `{!heapGS_gen hlc Σ} {L : lockG Σ} (γ: lock_name) : iProp Σ;
  ...
  acquire_spec `{!heapGS_gen hlc Σ} {L : lockG Σ} γ lk R :
    {{{ is_lock (L:=L) γ lk R }}} acquire lk {{{ RET #(); locked (L:=L) γ ∗ R }}};
  release_spec `{!heapGS_gen hlc Σ} {L : lockG Σ} γ lk R :
    {{{ is_lock (L:=L) γ lk R ∗ locked (L:=L) γ ∗ R }}} release lk {{{ RET #(); True }}}
```

Instances (`spin_lock.v`, `ticket_lock.v`) keep their invariants
`Local Definition` (`lock-invariant.md`). The seal pattern (`_def`, `_aux :
seal`, `unseal`, `seal_eq`) is in `iris/base_logic/lib/ghost_map.v` L27-34.
Paper: Parkinson, Bierman, "Separation logic and abstraction", POPL 2005
(<https://doi.org/10.1145/1040305.1040326>).
