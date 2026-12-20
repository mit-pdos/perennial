# Logically atomic specs (atomic updates, AU/AACC)

**Implementation aspect.** An operation takes many steps (locks, retries,
messages over a network), yet clients rely on it taking effect at one instant
relative to other threads' operations, and want to keep their own invariant
about the abstract state in step with it, without the library knowing that
invariant.

**Technique.** State the spec with an **atomic update**: the caller passes a
view shift that, at the linearization point, opens the caller's invariants
(mask `⊤ ∖ E` to `∅`), gives the library the abstract state `α x`, and takes
back the new state `β x y` in exchange for the caller's postcondition. Two
forms:
- the **plain fancy update** (TaDA-style; Perennial's `<<{ }>>` sugar and the
  hand-written `|={⊤ \ ↑N,∅}=> ∃ s, own s ∗ (own s' ={∅,⊤ \ ↑N}=∗ Φ)` specs):
  fired once, no abort; enough when the implementation commits at one step it
  owns;
- **Iris's `AU`** (a greatest fixpoint of an abortable accessor, `AACC`): can be
  opened, inspected and closed again (`abort`) any number of times before the
  commit; needed when the implementation peeks at the state before deciding,
  or when the AU is stored in an invariant for helping (`helping.md`).
A persistent AU (`□ AU …`) fits a request that may be applied many times
(read-index, raft proposals): each application fires it with the same result.

## Lean (Perennial): the sugar and a `sync` spec

`Perennial/ProgramLogic/AtomicFupd.lean` L1-11 (header):

```lean
/-
Sugar for TaDA-style logically atomic
specs whose linearization point is witnessed by a plain fancy update, without
iris's `atomic_update` (`AU`) fixpoint.

  `{{ P }} <<{ ∀∀ x, α }>> e @@ Eo <<{ ∃∃ y, β }>> {{ z, RET v; Q }}`

unfolds to

  `□ ∀ Φ, P -∗ (▷ |={⊤∖Eo,∅}=> ∃ x, α ∗ ∀ y, β -∗ |={∅,⊤∖Eo}=> ∀ z, Q -∗ Φ v) -∗
     WP e @ ⊤ {{ Φ }}`
```

`Perennial/Spec/sync/RWMutex__Lock.lean` L27-33, written out by hand in that form:

```lean
abbrev sync.rwmutex.RWMutex.Lock.spec : Prop :=
  ∀ (γ : RWMutexNames) (rw : Loc) (N : Namespace),
    ⊢ ∀ Φ : val → IProp GF,
      iprop(isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isRWMutex rw γ N) -∗
      ▷ (|={⊤ \ ↑N,∅}=> ∃ state, ownRWMutex γ state ∗
          (⌜state = .RLocked 0⌝ → ownRWMutex γ .Locked ={∅,⊤ \ ↑N}=∗ Φ #())) -∗
      WP (App (Val (rw @!! go.GoType.PointerType RWMutex.ty @!! go!"Lock")) (Val #())) {{ Φ }}
```

The caller's update may be offered a state other than `RLocked 0` (another
reader holds it): then it must give up (`→` with a false premise), and the
implementation retries. `sync.WaitGroup.Add`/`Wait`, `RWMutex.RLock` and the
channel's `sendAu`/`recvAu` (`channels.md`) use the same shape.

## Lean (iris-lean): `AU` and `AACC`

`Iris/Iris/BI/Lib/Atomic.lean` (iris-lean at `40e6418437a794dcd0429bfbe4d6b60fdafb2ecd`) L26-28, L120-122:

```lean
def atomic_acc (Eo Ei : CoPset) (α : TA.Arg → PROP) (P : PROP)
    (β Φ : TA.Arg → TB.Arg → PROP) : PROP := iprop%
    |={Eo,Ei}=> ∃.. x, α x ∗ ((α x ={Ei,Eo}=∗ P) ∧ (∀.. y, β x y ={Ei,Eo}=∗ Φ x y))
...
def atomic_update (Eo Ei : CoPset) (α : TA.Arg → PROP)
    (β Φ : TA.Arg → TB.Arg → PROP) : PROP :=
  bi_greatest_fixpoint (atomic_update_pre Eo Ei α β Φ) ()
```

Notation: `AU <{ ∃∃ x, α }> @ Eo, Ei <{ ∀∀ y, β, COMM Φ }>`; lemmas
`aupd_aacc`, `aacc_aupd_commit`, `aacc_aupd_abort`. `atomic_wp` is in
`Iris/Iris/ProgramLogic/Atomic.lean`.

## Lean (etcd-grove): persistent AUs over raft's log

`Proof/go_etcd_io/raft/v3/Protocol/GhostState.lean` L1253-1255 and
`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRequest.lean` L1364-1366
(etcd-grove `lean` `3bf9787267d`):

```lean
def readAu (γ : RaftNames) (Qr : List EntryM → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (L : List EntryM), rLog γ L }> @ ⊤ \ ↑(raftN γ), ∅
              <{ rLog γ L, COMM □ Qr L }>)
```

```lean
def kvAu1 (γk : KVNames) (f : KVState → KVState) (Q : KVState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)
```

`readAu` is persistent with a persistent result: a read-index request may be
served more than once, each time at the current committed log `L`, without
changing it. `kvAu1` is a one-shot KV update `σ ↦ f σ`: a client write; its
at-most-once firing comes from a deposit token (`tokens.md`).

## Rocq (Iris)

`iris/bi/lib/atomic.v` L22-24 (Iris mirror `9ef17a3`):
<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris/bi/lib/atomic.v#L22-L24>
and a spec, `iris_heap_lang/lib/increment.v` L104-107:

```coq
  Lemma incr_spec (l: loc) :
    heap_inv -∗
    <<{ ∀∀ (v : Z), l ↦ #v }>>
      incr #l @ ↑atomic_heapN
    <<{ l ↦ #(v + 1) | RET #v }>>.
```

Papers: Jung et al., "Iris from the ground up", JFP 2018,
<https://cs.au.dk/~birke/papers/iris-journal.pdf> (logically atomic triples
in Iris); da Rocha Pinto, Dinsdale-Young, Gardner, "TaDA: A Logic for Time and
Data Abstraction", ECOOP 2014,
<https://www.doc.ic.ac.uk/~pg/publications/daRochaPinto2014TaDA.pdf>; Jung,
"Logical atomicity in Iris: the good, the bad, and the ugly", Iris Workshop
2019 (slides), <https://people.mpi-sws.org/~jung/iris/talk-iris2019.pdf>.
