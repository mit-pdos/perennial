# Distributed protocol invariants (1): message predicates

**Implementation aspect.** Nodes share no memory: a node acts on a message's
contents (an append, a vote, a reply), and the network may drop, delay, reorder
or duplicate it. The receiver must learn something true about the sender's
state when it was sent.

**Technique.** Give every message (per address, RPC id or message type) a
**persistent** predicate stated with the protocol's monotone ghost state
(lower bounds, frozen entries, `□` facts). The sender proves it when sending;
because it is persistent and only quotes facts that never become false,
duplication and delay are harmless, and the receiver gets it on receipt.
Resources that must not be duplicated travel in a separate, non-persistent
part, delivered at most once.

## Rocq (Grove): an RPC handler's spec as a saved spec

`src/program_proof/grove_shared/urpc_spec.v` L15-28 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/grove_shared/urpc_spec.v#L15-L28>

```coq
Polymorphic Record RpcSpec :=
  {
    spec_ty : Type;
    spec_Pre : spec_ty → list u8 → iProp Σ;
    spec_Post : spec_ty → list u8 → list u8 → iProp Σ
  }.

Program Definition RpcSpec_Spec (spec : RpcSpec) : savedSpecO Σ (list u8) (list u8) :=
  λ args, λne (Φ : list u8 -d> iPropO Σ), (∃ x,
    spec.(spec_Pre) x args ∗ (∀ rep, spec.(spec_Post) x args rep -∗ Φ rep))%I.
Next Obligation. solve_proper. Qed.

Definition is_urpc_spec Γsrv (host:u64) (rpcid:u64) (spec : RpcSpec) :=
  is_urpc_spec_pred Γsrv host rpcid (RpcSpec_Spec spec).
```

Each (host, rpc id) is bound once to a saved spec; a client that knows
`is_urpc_spec` calls the RPC with the handler's precondition and gets its
postcondition. The arguments are bytes: the precondition says what they
encode.

## Rocq (Tulip): a Paxos append request's payload

`src/program_proof/tulip/paxos/inv.v` L578-584 (tulip-proof `3c7d30e`):
<https://github.com/mit-pdos/tulip-proof/blob/3c7d30ebd348189f2d1869dff253ebc3010c7925/src/program_proof/tulip/paxos/inv.v#L578-L584>

```coq
  Definition safe_append_entries_req
    γ nids (term lsnlc lsne : u64) (ents : list byte_string) : iProp Σ :=
    ∃ (logleader logcmt : list byte_string),
      "#Hpfb"       ∷ prefix_base_ledger γ (uint.nat term) logleader ∗
      "#Hpfg"       ∷ prefix_growing_ledger γ (uint.nat term) logleader ∗
      "#Hlogcmt"    ∷ safe_ledger_above γ nids (uint.nat term) logcmt ∗
      "%Hlogleader" ∷ ⌜(uint.nat lsne ≤ length logleader)%nat⌝ ∗
      "%Hents"      ∷ ⌜drop (uint.nat lsne) logleader = ents⌝ ∗
      "%Hlogcmt"    ∷ ⌜length logcmt = uint.nat lsnlc⌝.
```

Every conjunct is persistent (`#`, `%`): the entries are a suffix of the term
leader's log as of sending (`prefix_*_ledger`), and the commit index the leader
sends is backed by a log already safe (`safe_ledger_above`). `safe_pxreq`
(L586) dispatches on the request type and is declared `Persistent`.

## Rocq (Aneris): socket protocols plus a message-soup invariant

`aneris/examples/consensus/paxos_prelude.v` L297-303 (logsem/aneris `59ae379`):
<https://github.com/logsem/aneris/blob/59ae37946838df77fb2c573803b68462a3af9d0f/aneris/examples/consensus/paxos_prelude.v#L297-L321>

```coq
  Definition learner_si : socket_interp Σ :=
    (λ m, ∃ (a : Acceptor) (b : Ballot) (val : Value),
        (* phase 2b message *)
        ⌜s_is_ser learner_serialization ($b, $val) (m_body m)⌝ ∗
        ⌜m_sender m = `a⌝ ∗
        shot b val ∗
        msgs_elem_of (msg2b a b val))%I.
```

A socket's interpretation (`socket_interp`) is the message predicate; the
global `messages_coh` ties all sockets' message sets to the abstract Paxos
model's set (`refinement.md`).

## Lean (etcd-grove): raft's network payload

`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Net.lean` L78-84 and
`Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvNet.lean` L39-49 (etcd-grove `lean` `3bf9787267d`):

```lean
structure NetPayload (GF : BundledGFunctors) [GooseExts] where
  P : MsgSt → IProp GF
  O : MsgSt → IProp GF
  once : MsgSt → Prop
  P_pers : ∀ st, Persistent (P st)
  dup : ∀ st, ¬ once st → ⊢ |==> O st
...
def srvNet (γ : SrvRaft) : NetPayload GF :=
  letI := srvStor (GF := GF) γ
  { P := fun st => iprop(∃ sid, sentMsg γ.cl srvClusterN sid st ∗
        nodeSnapStepped γ.cl st.msg.To' (decide (st.msg.Type' = MsgSnap)))
    O := fun st => msgCredits γ.cl srvClusterN st
    once := fun st => st.msg.Type' = MsgReadIndex ∨ st.msg.Type' = MsgProp
    P_pers := fun st => by infer_instance
    dup := fun st h => msgCredits_intro γ.cl srvClusterN st (fun e => h (Or.inr e))
```

The split is explicit: `P` is the persistent protocol fact (`sentMsg`, a raft
message some node really sent, sealed in `Proof/go_etcd_io/raft/v3/InvNode.lean`
L413); `O` is owned (`msgCredits`), and for the message types in `once` it
must be delivered at most once, while for the others `dup` re-creates it, which
is what makes a duplicating network sound. The HTTP layer above has its own
per-path request predicates: `raftProto` and `raftHttpNet`
(`etcdserver/api/rafthttp/Stream.lean` L653, L688).
