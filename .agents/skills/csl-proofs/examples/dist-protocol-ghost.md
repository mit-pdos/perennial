# Distributed protocol invariants (2): ghost state shared across nodes

**Implementation aspect.** Nodes accept log entries only from the current
epoch's (term's) leader and move to higher epochs over time; an entry is
decided once enough replicas accepted it, and no later epoch may lose it. Each
node sees only its own state and messages.

**Technique.** Model the protocol with per-node, per-epoch ghost state: each
node owns the authority of its epoch counter and its accepted log for each
epoch (mono lists), and hands out lower bounds in messages
(`mono-lower-bounds.md`). A single system invariant then states the global
facts in terms of those lower bounds: what is committed (`committed_by`), and
that every newer proposal extends every older committed log
(`old_proposal_max`). The per-node code proof only manipulates its own
authorities; the cross-node facts are all persistent.

## Rocq (Grove, primary/backup): commitment and the system invariant

`src/program_proof/simplepb/pb_protocol.v` L94-101, L502-509 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/simplepb/pb_protocol.v#L94-L101>

```coq
Definition committed_by γsys epoch σ : iProp Σ :=
  ∃ conf, is_epoch_config γsys epoch conf ∗
      ∀ γsrv, ⌜γsrv ∈ conf⌝ → is_accepted_lb γsrv epoch σ.

Definition old_proposal_max γsys epoch σ : iProp Σ := (* persistent *)
  □(∀ epoch_old σ_old,
   ⌜int.nat epoch_old < int.nat epoch⌝ →
   committed_by γsys epoch_old σ_old → ⌜σ_old ⪯ σ⌝).
...
Definition is_repl_inv γsys := inv sysN
(
  ∃ σ epoch,
  own_pb_log γsys σ ∗
  committed_by γsys epoch σ ∗
  is_proposal_lb γsys epoch σ ∗
  is_proposal_facts γsys epoch σ
).
```

In primary/backup every replica of the epoch's configuration must accept
(`∀ γsrv ∈ conf`), so no quorum intersection is needed; MultiPaxos's
`committed_by` replaces it by a majority (`dist-quorum.md`). `own_pb_log` is
the client-visible log: the invariant says it is committed in some epoch.

## Lean (etcd-grove): raft's per-node vote table and per-term logs

`Proof/go_etcd_io/raft/v3/Protocol/GhostState.lean` L545-547, L592-595, L1040-1042, L1091-1099 (etcd-grove `lean` `3bf9787267d`):

```lean
def VoteHistOk (voted : GMap w64 w64) (s : PState) : Prop :=
  (∀ t, (voted !! t).isSome → uint.Z t ≤ uint.Z s.term) ∧
  voted !! s.term = (if s.vote = W64 0 then none else some s.vote)
...
def TermsOk (terms : GMap w64 TermRec) (s : PState) : Prop :=
  ∀ t, (terms !! t).isSome →
    uint.Z t < uint.Z s.term ∨
    (t = s.term ∧ s.role ≠ .candidate)
...
def votesTbl (γ : RaftNames) : IProp GF :=
  iprop([∗map] v ↦ γv ∈ γ.reVotes, ∃ voted : GMap w64 w64,
    ghostMapAuth γv (1 : Qp).half voted ∗ [∗map] T ↦ c ∈ voted, voteJust γ v T c)
...
def committedJust (γ : RaftNames) (l : List EntryM) : IProp GF :=
  ...
  iprop(⌜l = γ.reBoot ∧ PlogWf base0 γ.reBoot ∧ ∀ e ∈ γ.reBoot, e.Term' = W64 1⌝ ∨
    ∃ t n G ldr, cq γ t n G ∗ ⌜l = G.take (uint.Z n).toNat⌝ ∗
    isLeader γ ldr t ∗ cmtLb γ ldr t n)
```

- Each voter's vote history is a ghost map term → candidate, half in the
  global table (the other half is the node's); `VoteHistOk` ties it to the
  node's `(term, vote)` (a node never votes twice in a term, and never
  votes in a term it has not reached: `vote_hist_fresh`).
- Each term's leader allocates that term's log as a ghost map
  (`leadLogOwn`, `ghost-map.md`); `TermsOk` says a node only has logs for
  terms it has reached.
- The committed log is justified by a commit quorum `cq` of some term `t`,
  plus `t`'s leader's own commit lower bound.
- What clients see is the sealed lower bound
  `isCommittedLogLb` (`Proof/go_etcd_io/raft/v3/InvApi.lean` L341: a
  `monoListLbOwn` of the full log), and `committedAtTerm` (`InvNode.lean`
  L1853).

## Rocq (Tulip): per-node state with term-indexed ledgers

`src/program_proof/tulip/paxos/inv.v` L103-122 (tulip-proof `3c7d30e`), quoted in
`crash-distribution.md`: each node owns halves of its current term, ledger term,
committed lsn and log, with persistent `prefix_base_ledger`/`prefix_growing_ledger`
facts per accepted term (`#Hpsalbs`, `#Hpsaubs`) and `safe_ledger_above` for the
committed prefix.
