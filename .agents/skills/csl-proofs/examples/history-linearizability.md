# Linearizability via a ghost history log

**Implementation aspect.** Clients call a concurrent library and record
(invocation, response, wall-clock times) for an offline linearizability
checker such as porcupine; the claim to prove is that the recorded history has
a linearization, i.e. an order consistent with real time in which a
sequential model accepts every operation.

**Technique.** Keep a **ghost log** of the operations in linearization order,
in an invariant beside the library's abstract state: each operation's
logically atomic update (`logical-atomicity.md`) appends one record
`(client, input, output, τ)` at its linearization point, where `τ` is read
from a logically atomic monotone clock at that point. The invariant says the
sequential model runs the log to the current state, and the log is sorted by
`τ`; each client owns its own records (a ghost map fragment), and checks at
return that `call ≤ τ ≤ return`. Linearizability of the recorded history is
then a pure lemma about the log. A system whose own log is the linearization
(raft's committed log) gives this for free: linearize each client operation
at the log entry that applies it.

## Lean (etcd-grove): `lintest`, a porcupine driver

`Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/Defs.lean` L80-92,
L389-396, L419-422 (etcd-grove `lean` `3bf9787267d`):

```lean
/-- A monotone, logically atomic clock (see the file header). -/
def clockSpec (clockVal : w64 → IProp GF) (Eclk : CoPset) (f : GoFunc) : IProp GF :=
  iprop(<<{ ∀∀ t, clockVal t }>> (App (Val #f) (Val #())) @@ Eclk
    <<{ ∃∃ t', clockVal t' ∗ ⌜sint.Z t ≤ sint.Z t'⌝ }>> {{ RET #t'; True }})

/-- A library operation, logically atomic against the model, lent the calling goroutine's
thread token (see the file header). -/
def applySpec (S : ModelSpec GF σ) (inOk : GoInterface → IProp GF) (libState : σ → IProp GF)
    (Eapp : CoPset) (f : GoFunc) : IProp GF :=
  iprop(∀ i : GoInterface,
    {{ inOk i ∗ threadTok }} <<{ ∀∀ s, libState s }>> (App (Val #f) (Val #i)) @@ Eapp
    <<{ ∃∃ s' o, libState s' ∗ ⌜S.M.step s (i, o) = some s'⌝ }>>
    {{ (o' : GoInterface), RET #o'; ⌜∀ s, S.M.step s (i, o') = S.M.step s (i, o)⌝ ∗
        S.ioOk i o' ∗ threadTok }})
```

```lean
structure InvOk {σ α : Type} (M : SeqModel σ α) (n : Nat) (s : σ) (t : w64)
    (L : List (LinRec α)) (Ls : GMap Nat (ClientV α)) : Prop where
  runs : run M M.init (L.map LinRec.io) = some s
  sorted : L.Pairwise fun a b => a.τ ≤ b.τ
  le_t : ∀ e ∈ L, e.τ ≤ sint.Z t
  lr_le : ∀ c v, Ls.lookup c = some v → sint.Z v.2 ≤ sint.Z t
  dom : ∀ c v, Ls.lookup c = some v → c < n
  filt : ∀ c, L.filter (fun e => e.c == c) = toRecs c (recsOf Ls c)
...
abbrev linInv (M : SeqModel σ α) (libState : σ → IProp GF) (clockVal : w64 → IProp GF)
    (n : Nat) (γ : GName) : IProp GF :=
  iprop(∃ (s : σ) (t : w64) (L : List (LinRec α)) (Ls : GMap Nat (ClientV α)),
    libState s ∗ clockVal t ∗ ghostMapAuth γ 1 Ls ∗ ⌜InvOk M n s t L Ls⌝)
```

- `runs`: the model accepts the log and reaches the library's current state.
- `sorted`/`le_t`: records are in clock order, none in the future, so the log
  order respects real time.
- `filt`: client `c`'s records are exactly the log entries of `c`, owned by
  `c` (its ghost-map entry), so its `call ≤ τ ≤ return` (`ClientOk`, L401) is
  checked locally.
- The pure lemma from these records to porcupine's acceptance is in
  `LinTheory.lean` (`clientRecs`, `RecOk`).

## Lean (etcd-grove): linearizing at raft's committed log

`readAu`/`kvAu1` (`logical-atomicity.md`) make every KV request an atomic
update of the state machine that raft's committed log defines; the request's
linearization point is the step that applies its log entry, so the committed
log is the history. Clients keep lower bounds of it (`srvRLogLb`,
`mono-lower-bounds.md`).

## Other approaches

- Compass (Dang et al., PLDI 2022, <https://plv.mpi-sws.org/compass>):
  library specs as event graphs with a commit order, for relaxed memory; code
  under `gitlab.mpi-sws.org/iris/gpfsl` (`gpfsl-examples`, paths unverified).
- Zhang, Gregersen, Tassarotti, "Completeness of Logical Atomicity for
  Linearizability in Concurrent Separation Logic", arXiv 2607.11435 (2026),
  <https://arxiv.org/abs/2607.11435>: every linearizable structure has a
  logically atomic Iris spec, so the AU form loses nothing.
