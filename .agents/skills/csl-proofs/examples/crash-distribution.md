# Distributed protocol invariants (4): crash plus distribution

**Implementation aspect.** A replica crashes and restarts from its disk while
the others keep running; what it promised before the crash (a vote, an
accepted entry, an acknowledgement) must still hold after, or the cluster
could decide two different values.

**Technique.** Put each node's **protocol** ghost state (the authorities of
its votes, accepted logs, epoch: everything other nodes rely on) under the
node's **durable** state, not its memory: the invariant of the node's file
says the file encodes a protocol state, and owns that state's ghost
authority. A crash loses memory but not the file, so after restart the node
re-reads the file and recovers the same authority. In-memory state is a
separate, volatile copy tied to the durable one. See `durable-state.md` for
how the durable part itself is stated.

## Rocq (Grove, MultiPaxos): the file encodes the protocol state

`src/program_proof/mpaxos/definitions.v` L195-199 and `own_Server`, L232-240 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/mpaxos/definitions.v#L195-L241>

```coq
Definition own_file_inv γ γsrv (data:list u8) : iProp Σ :=
  ∃ pst,
  "%Henc" ∷ ⌜ encodes_paxosState pst data ⌝ ∗
  "Hghost" ∷ own_paxosState_ghost γ γsrv pst
.
...
Definition own_Server (s:loc) γ γsrv : iProp Σ :=
  ∃ (f:loc) (ps:loc) pst γf data,
  ...
  "Hfile" ∷ own_AsyncFile fileN f γf (own_file_inv γ γsrv) data ∗
  "Hvol" ∷ paxosState.own_vol ps pst ∗
  "#HP" ∷ □ Pwf pst.(paxosState.state) ∗
  "%HencPaxos" ∷ ⌜ encodes_paxosState pst data ⌝
```

`own_AsyncFile` (Grove's asynchronously-durable file) carries the predicate
`own_file_inv`: whatever data is durable decodes to a paxos state whose ghost
(epoch, accepted log, vote tokens) the file owns. The server's memory
(`own_vol`) is a volatile copy at the same `pst`.

## Rocq (Tulip): a node's state is its write-ahead log, replayed

`src/program_proof/tulip/paxos/inv.v` L103-122 (tulip-proof `3c7d30e`):
<https://github.com/mit-pdos/tulip-proof/blob/3c7d30ebd348189f2d1869dff253ebc3010c7925/src/program_proof/tulip/paxos/inv.v#L103-L122>

```coq
  Definition node_inv γ nids nid terml : iProp Σ :=
    ∃ ds psa termc lsnc logn wal,
      "Hds"      ∷ own_past_nodedecs γ nid ds ∗
      "Hpsa"     ∷ own_accepted_proposals γ nid psa ∗
      "Htermc"   ∷ own_current_term_half γ nid termc ∗
      "Hterml"   ∷ own_ledger_term_half γ nid terml ∗
      "Hlsnc"    ∷ own_committed_lsn_half γ nid lsnc ∗
      "Hlogn"    ∷ own_node_ledger_half γ nid logn ∗
      "Hacpt"    ∷ own_accepted_proposal γ nid terml logn ∗
      "Hlsnps"   ∷ ([∗ set] t ∈ free_termps nid termc, own_free_prepare_lsn γ t) ∗
      "Hwalnode" ∷ own_node_wal_half γ nid wal ∗
      "#Hpsalbs" ∷ ([∗ map] t ↦ v ∈ psa, prefix_base_ledger γ t v) ∗
      "#Hpsaubs" ∷ ([∗ map] t ↦ v ∈ psa, prefix_growing_ledger γ t v) ∗
      "#Hsafel"  ∷ safe_ledger_above γ nids terml (take lsnc logn) ∗
      "%Hfixed"  ∷ ⌜fixed_proposals ds psa⌝ ∗
      "%Hdompsa" ∷ ⌜free_terms_after terml (dom psa)⌝ ∗
      "%Hlends"  ∷ ⌜length ds = termc⌝ ∗
      "%Htermlc" ∷ ⌜(terml ≤ termc)%nat⌝ ∗
      "%Hltlog"  ∷ ⌜(lsnc ≤ length logn)%nat⌝ ∗
      "%Hexec"   ∷ ⌜execute_paxos_cmds wal = PaxosState termc terml lsnc logn⌝.
```

The last conjunct is the recovery invariant: replaying the node's write-ahead
log (`wal`, half owned here, half by the durable file) gives exactly the
node's protocol state. The global `paxos_inv` (L484) holds `node_inv` for every
node.

## Lean (etcd-grove): the member-disk interface of the per-machine crash theorem

`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/robust/Facade.lean`
L62-68, L80-83, L147-154 (etcd-grove `lean` `3bf9787267d`):

```lean
structure MemberDiskI (GF : BundledGFunctors) where
  disk : GName → GooseLocalGS GF → MemberDur → IProp GF
  proto : GName → GooseLocalGS GF → MemberDur → IProp GF
  keep : GName → GooseLocalGS GF → IProp GF
  code : GName → GooseLocalGS GF → MemberDur → IProp GF
  builtO : Option (GName → GooseLocalGS GF → MemberDur → Loc → ReqNames → apply.AEnv GF → Loc → NetNames GF → w64 →
    lease.Mode → GName → IProp GF) := none
...
def memberGenR (I : MemberDiskI GF) (C : MemberCl) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩
  iprop(etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
    ∃ (γm : GName) (ds : MemberDur), I.disk γm (atCtx L) ds ∗ I.proto γm (atCtx L) ds)
...
abbrev MemberDiskI.crash.law (I : MemberDiskI GF) (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Fs.Hist) (γm : GName),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC GF := ⟨G, L⟩;
    (⊢ I.keep γm L -∗ £ crashCredits -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), I.disk γm' L' ds' ∗ I.proto γm' L' ds')
```

- Each generation `L` of an etcd member starts from `disk ∗ proto` at an
  abstract durable state `ds` (`memberGenR`): `disk` is the member's durable
  files, `proto` the
  protocol state other members rely on (raft's per-node `raftState`: its
  votes and acknowledgements).
- The boot law turns them into the running code's resources and a `keep`;
  the crash law takes the `keep`, the generation's `crashed` token and the
  file extension's crash rest (`Fs.crashRest`, the old generation's
  authorities tied to the new one's fresh names) and gives `disk ∗ proto` at
  the next generation, at fresh ghost names.
- The file's comment above `MemberDiskI.crash.law` argues why `∃ γm' ds'` is
  sound: `proto` holds the exclusive `raftState` of the member's id, which raft
  never re-mints, so a crash cannot roll the member's votes back.
- The per-machine theorem over this interface is `etcdBootCOff_img`
  (`.../examples/etcd/dist/crash/skel/ThmAImageLinked.lean`).
