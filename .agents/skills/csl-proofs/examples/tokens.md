# Exclusive tokens and at-most-once rights

**Implementation aspect.** Something may happen at most once (a request is
deposited once, a reply is taken once, a crash's contents are claimed once, a
`sync.Once` body runs once), or one party must be the only one able to take a
step (the lock holder, the current leader of a term).

**Technique.** An exclusive ghost token (`token γ`, `token_exclusive`). Keep
it in the invariant's "not yet" branch; whoever takes the step must give the
token in exchange, so a second taker would need a second copy, and the two
combine to `False`. A token in a ghost map (`k ↪[γ] ()`) gives one right per
key.

## Lean (Perennial): `Perennial/Ghost/Token.lean`

L18, L29, L32:

```lean
def token (γ : GName) : IProp GF := own γ (excl () : Excl Unit)
...
theorem token_alloc : ⊢ |==> ∃ γ, token (GF := GF) γ :=
...
theorem token_exclusive (γ : GName) : ⊢ token (GF := GF) γ -∗ token γ -∗ False := by
```

The `sync.Mutex` proof uses a ghost-variable token for "the lock is held":
`Perennial/Proof/internal/sync/Base.lean` L242 (`abbrev tok (γ : GName) : IProp GF
:= ghostVar γ 1 ()`), and `ownLockDef γ _m := tok γ.lk` (L327); see
`lock-invariant.md`.

## Lean (etcd-grove): one deposit per proposal

`Proof/go_etcd_io/raft/v3/Protocol/GhostState.lean` L1198-1199 (etcd-grove `lean` `3bf9787267d`):

```lean
/-- The token for depositing `d` the first time (an element of the client's map
`reFresh`). -/
def propFresh (γ : RaftNames) (d : List w8) : IProp GF :=
  d ↪[γ.reFresh] ()
```

A per-key token: the first deposit of proposal `d` consumes it, so the
proposer's logically atomic update (`propIs`, `saved-predicates.md`) fires at
most once even though raft may commit `d` more than once.

## Rocq (Grove, primary/backup): one token per epoch

`src/program_proof/simplepb/primary_protocol.v` L63-64 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/simplepb/primary_protocol.v#L63-L64>

```coq
Definition own_escrow_toks γsrv epoch : iProp Σ :=
  [∗ set] epoch' ∈ (fin_to_set u64), ⌜int.nat epoch' ≤ int.nat epoch⌝ ∨ own_tok γsrv epoch'
```

One token per future epoch: a replica gives up the token of each epoch it
enters, and the tokens are what the escrow of `escrow.md` is released with.
