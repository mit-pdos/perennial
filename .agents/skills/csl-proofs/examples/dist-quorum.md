# Distributed protocol invariants (3): quorums

**Implementation aspect.** A value is decided once a majority of replicas
acknowledges it, and a later leader is elected by (or reads from) another
majority; nothing forces the two majorities to be the same nodes.

**Technique.** State "committed" as a persistent conjunction over a quorum of
per-replica facts (`[∗ set] r ∈ Q, accepted_lb r …` with `⌜quorum Q⌝`), prove
one **pure** quorum-intersection lemma, and in the safety argument intersect
the commit quorum with the vote (or read) quorum to find one replica whose
monotone ghost state carries the fact across. Keep the intersection pure; the
separation-logic part only ever needs the one replica in the intersection.

## Rocq (Grove, MultiPaxos): majority commit, overlap, vote tokens

`src/program_proof/mpaxos/protocol_proof.v` L77-81, L680-695 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/mpaxos/protocol_proof.v#L680-L695>

```coq
Definition committed_by epoch σ : iProp Σ :=
  ∃ (W:gset nat),
  ⌜(∀ s, s ∈ W → s < length config)⌝ ∗
  ⌜2 * (size W) > length config⌝ ∗
  ([∗ list] s0↦γsrv' ∈ config, ⌜s0 ∈ W⌝ → is_accepted_lb γsrv' epoch σ).
...
Definition is_vote_inv γsys := inv sysN
(
  [∗ set] e ∈ (fin_to_set u64),
  (∃ (W:gset nat), ⌜validSet W⌝ ∗ ⌜2 * (size W) > length config⌝ ∗
  [∗ list] s↦γsrv ∈ config, ⌜s ∈ W⌝ → own_vote_tok γsrv e) ∨
  own_proposal γsys e []
).

Lemma quorum_overlap W1 W2 :
  validSet W1 →
  2 * (size W1) > length config →
  validSet W2 →
  2 * (size W2) > length config →
  ∃ x γsrv, x ∈ W1 ∧ x ∈ W2 ∧
            config !! x = Some γsrv
```

`is_vote_inv` is also an escrow (`escrow.md`): for each epoch, either a quorum
of replicas' vote tokens sits in the invariant, or the epoch's proposal
authority has been released, so a candidate must collect a majority of votes
to become the proposer of the epoch.

## Rocq (Tulip): classic and fast quorums

`src/program_proof/rsm/pure/quorum.v` L17-18, L105-108 and
`src/program_proof/tulip/inv_group.v` L91-104 (tulip-proof `3c7d30e`):
<https://github.com/mit-pdos/tulip-proof/blob/3c7d30ebd348189f2d1869dff253ebc3010c7925/src/program_proof/rsm/pure/quorum.v#L105-L108>

```coq
  Definition cquorum c q :=
    q ⊆ c ∧ cquorum_size c q.
...
  Lemma cquorums_overlapped c q1 q2 :
    cquorum c q1 ->
    cquorum c q2 ->
    ∃ x, x ∈ q1 ∧ x ∈ q2.
```

```coq
  Definition quorum_voted γ (gid : u64) (ts rk : nat) (cid : coordid) : iProp Σ :=
    ∃ (ridsq : gset u64),
      ([∗ set] rid ∈ ridsq, is_replica_backup_vote γ gid rid ts rk cid) ∧
      ⌜cquorum rids_all ridsq⌝.
...
  Definition quorum_fast_pdec γ (gid : u64) (ts : nat) (p : bool) : iProp Σ :=
    ∃ (ridsq : gset u64),
      ([∗ set] rid ∈ ridsq, is_replica_pdec_at_rank γ gid rid ts O p) ∗
      ⌜fquorum rids_all ridsq⌝.
```

Tulip's fast path needs a larger (`fquorum`) set; the pure file proves the
overlap lemmas for each combination, and the ghost-state file only quantifies
over the set.

## Lean (etcd-grove): raft quorums, including joint configurations

`Proof/go_etcd_io/raft/v3/Protocol/Model.lean` L1391-1397 and
`Protocol/StepC.lean` L73, L148-150 (etcd-grove `lean` `3bf9787267d`):

```lean
def IsQuorum (q : GSet w64) : Prop := size cfg < 2 * size (q ∩ cfg)

/-- Two quorums meet. This is the whole content of election safety; ... -/
theorem quorums_intersect (q1 q2 : GSet w64) :
    IsQuorum cfg q1 → IsQuorum cfg q2 → ∃ x, x ∈ q1 ∧ x ∈ q2 := by
...
def JQuorum (c : CfgM) (q : GSet w64) : Prop := MajQ c.incoming q ∧ MajQ c.outgoing q
...
theorem JQuorum_intersect {c : CfgM} (hi : c.incoming ≠ ∅) {q1 q2 : GSet w64}
    (h1 : JQuorum c q1) (h2 : JQuorum c q2) : ∃ x, x ∈ q1 ∧ x ∈ q2 :=
```

The commit fact `cqAt` (`Protocol/Ghost.lean` L3165) is the Iris side: the
quorum is a pure `JQuorum c q` for the configuration `c` in force at the
entry, and each member contributes a persistent acknowledgement:

```lean
    ([∗map] v ↦ _u ∈ toMap q, ∃ i', ⌜uint.Z n ≤ uint.Z i'⌝ ∗ isAcked γ v t i') ∗
```

Configuration changes make the configuration itself part of the log, so
`cqAt` also recursively carries commit witnesses for the configuration
entries before it.
