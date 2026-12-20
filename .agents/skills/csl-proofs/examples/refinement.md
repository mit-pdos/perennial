# Refinement and simulation

**Implementation aspect.** The code is an optimized, concurrent or
distributed implementation of something with a simple specification: a
transaction system whose transactions should behave as if run atomically, a
protocol implementation (raft's `Step`) that should only take steps of an
abstract protocol, a fine-grained queue that should behave like a locked one.

**Technique.** Two common shapes:
- **Ghost abstract state that only takes abstract steps.** Keep the abstract
  model's state as ghost state owned by the implementation's node or object
  (`ownRaftGhost γ id s`), and prove a refinement obligation for each concrete
  step: whenever the code moves from `s` to `s'`, the ghost can take the
  abstract step (`StepC … s recv s'`) with all global invariants preserved.
  The code's proof then calls that lemma at each step.
- **Specification threads** (ReLoC, DaisyNFS/GoTxn's `trace_refines`): the
  precondition holds "the specification program `e'` is still to run"
  (`j ⤇ e'`); the implementation's WP must drive it to a related value. Steps
  of the spec thread are taken at the implementation's linearization points,
  possibly by another thread (`mpmc-queue.md`).
For distributed systems, Aneris relates the message soup to the abstract
model's message set (`dist-messages.md`).

## Lean (etcd-grove): raft's implementation refines its protocol model

`Proof/go_etcd_io/raft/v3/Protocol/GhostState.lean` L4083 (`ownRaftGhost`,
excerpt) and `Protocol/Refinement.lean` L6263-6270 (etcd-grove `lean` `3bf9787267d`):

```lean
def ownRaftGhost (γ : RaftNames) (id : w64) (s : PState) (md : Bool := false) : IProp GF :=
  iprop(∃ (γs : SlotNames) (V : DurMaps) (πc : List Prom) (kl : Option w64),
    ...
    "%Hhist"  ∷ ⌜VoteHistOk (virt V πc).voted s⌝ ∗
    -- 2026-10-31 (R7, R9): each message's facts, outright or behind the virtual maps' fragments
    "#Hout"   ∷ ([∗list] m ∈ s.outbox, outMsgOk γ id s πc (virt V πc) m) ∗
    "#Htally" ∷ ([∗map] v ↦ _u ∈ toMap (granted s.votes), isVote γ v s.term id) ∗
    "#Hlead"  ∷ leaderWit γ id s ∗
    "Hlg"     ∷ ownLogGhost γ id s kl (virt V πc) ∗
```

```lean
theorem ownRaftGhost_stepC (γ : RaftNames) (c : CfgM) (HC : CfgStatic γ c) (id : w64)
    (HT : TrackedOk γ c id)
    (B : Int) (HB : B < 2 ^ 64) (s : PState) (recv : List Msg) (s' : PState) :
    StepC c id B s recv s' →
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ ([∗list] m ∈ recv, recvMsg (GF := GF) γ m) -∗
      rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗ £ 1 -∗
      ownRaftGhost γ id s md ={⊤}=∗
      notCrashed ∗ ownRaftGhost γ id s' md := by
```

`ownRaftGhost` ties a node's protocol state `s` (term, vote, log, outbox) to
the shared ghost state (vote tables, term logs, `dist-protocol-ghost.md`),
including that every message in its outbox satisfies its message predicate.
`ownRaftGhost_stepC` is the refinement obligation: any step `StepC` of the
pure protocol model (`Protocol/StepC.lean`; the abstract model `StepR`,
`Protocol/StepR.lean` L156), given the received messages' facts, preserves it.
The code's proofs apply it at each protocol step the implementation takes.

## Rocq (ReLoC): the refinement judgment

`theories/logic/model.v` L85-97 (ReLoC, upstream
`gitlab.mpi-sws.org/iris/reloc`; verified on the GitHub mirror at commit
`d9cb8f89e83daa7a0385d303171296da5343d8be`):
<https://github.com/zachary-kent/reloc/blob/d9cb8f89e83daa7a0385d303171296da5343d8be/theories/logic/model.v#L85-L97>

```coq
  Definition refines_def (E : coPset)
           (e : expr) (e'k : rhs_t) (A : lrel Σ) : iProp Σ :=
    (∀ j : ref_id,
        match e'k with
        | inl e' => refines_right j e'
        | inr k  => ⌜j = k⌝
        end -∗
        |={E,⊤}=> WP e {{ v, ∃ v', refines_right j (of_val v') ∗ A v v' }})%I.

  Definition refines_aux : seal refines_def. Proof. by eexists. Qed.
  Definition refines := unseal refines_aux.
```

Papers: Frumin, Krebbers, Birkedal, "ReLoC: A Mechanised Relational Logic for
Fine-Grained Concurrency", LICS 2018, <https://cs.ru.nl/~dfrumin/reloc>;
"ReLoC Reloaded", LMCS 2021, <https://lmcs.episciences.org/7708>.

## Rocq (DaisyNFS / GoTxn): transactions refine atomic blocks

`src/program_proof/txn/twophase_refinement_thm.v` L16-21 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/txn/twophase_refinement_thm.v#L16-L21>

```coq
Lemma jrnl_refinement (es: @expr jrnl_op) σs gs e σ g (τ: @ty jrnl_ty.(@val_tys jrnl_op)) k:
  typed_translate.expr_transTy _ _ _ jrnl_trans jrnl_atomic_transTy ∅ es e τ →
  σ.(trace) = σs.(trace) →
  σ.(oracle) = σs.(oracle) →
  twophase_initP k σ σs →
  refinement.trace_refines e e σ g es es σs gs.
```

Code using GoTxn's begin/commit wrappers refines the same code with each
transaction in an `atomically` block. Paper: Chajed et al., "Verifying the
DaisyNFS concurrent and crash-safe file system with sequential reasoning",
OSDI 2022, <https://pdos.csail.mit.edu/papers/daisy-nfs:osdi22.pdf>.

## Rocq (Aneris): a Paxos implementation against its TLA+-style model

`aneris/examples/consensus/paxos_prelude.v` L317-320 (logsem/aneris `59ae379`):
<https://github.com/logsem/aneris/blob/59ae37946838df77fb2c573803b68462a3af9d0f/aneris/examples/consensus/paxos_prelude.v#L317-L321>

```coq
  Definition paxos_inv : iProp Σ :=
    ∃ δ, frag_st δ ∗ msgs_auth δ.(msgs) ∗
         maxBal_auth δ.(maxBal) ∗ maxVal_auth δ.(maxVal) ∗
         messages_coh δ ∗ ballot_inv δ.
```

`δ` is the state of the model in `paxos_model.v` ("follows the Paxos TLA+
specification"); the invariant owns its fragment and ties its message set to
the real network's (`messages_coh`). Paper: Krogh-Jespersen et al., "Aneris:
A Mechanised Logic for Modular Reasoning about Distributed Systems", ESOP
2020, <https://cpv.au.dk/pdfs/2020-esop-aneris-final.pdf>; Trillium
(Timany et al., POPL 2024, <https://arxiv.org/abs/2109.07863>) for
refinement of distributed systems to such models.
