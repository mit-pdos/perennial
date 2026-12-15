# Escrow invariants: a resource released on presenting a token

**Implementation aspect.** A resource is handed off asynchronously: its
producer puts it somewhere (a result slot, a reply, a completed offer, a
lease-protected state, a crashed generation's contents) and goes on; its
consumer comes later, maybe after the producer has gone. Nothing in the code
records who may take it.

**Technique.** An invariant of the shape `inv N (P ∨ tok)` (or with more
states, each "taken" state holding the token): the resource `P` sits in the
invariant until someone presents the exclusive token `tok` and leaves it in
`P`'s place. Only the token's owner can take `P`, and only once; whoever
fills the slot needs no token. Variants:
- `P ∗ tok₂ ∨ tok` to also say "not yet filled" (Perennial's
  `alloc_push_help_token`);
- `R ∨ condition ∗ tok`: the resource may be taken only once a persistent
  condition holds (a lease expired, a generation crashed);
- **cancelable invariants**: `inv N (P ∗ excl ∨ own 1)`, the token being the
  whole fraction of `own`, so the invariant can be cancelled to get `P` back
  for good.
- **permits**: the escrowed thing is a view shift (`token -∗ P` stated as an
  update), not a resource, as in xv6iris's disk write permits.

## Lean (Perennial): a reusable escrow, from the elimination stack

`Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/channel/elimination_stack/Base.lean` L143-147:

```lean
theorem alloc_push_help_token {E : CoPset} (N : Namespace) (P : IProp GF) :
    ⊢ |={E}=> ∃ γs, (token γs ={↑N}=∗ ▷ P) ∗ (▷ P ={↑N}=∗ token γs) := by
  imod token_alloc with ⟨%γs, Htok⟩
  imod token_alloc with ⟨%γs2, Htok2⟩
  imod inv_alloc N E iprop(P ∗ token γs2 ∨ token γs) $$ [Htok] with #Hescrow
```

The lemma packages the escrow as two view shifts: whoever has `▷ P` can
deposit it and receive `token γs`; whoever has `token γs` can withdraw `▷ P`.
The pusher deposits its postcondition `Φ #()` at offer time; the popper that
completes the push gets `token γs` from the channel invariant and hands it
back to the pusher (`helping.md`). `alloc_pop_help_token` (L165) is the
value-carrying variant, with a ¾ ghost variable as the token.

## Lean (iris-lean): cancelable invariants

`Iris/Iris/Instances/Lib/CInvariants.lean` (iris-lean at
`40e6418437a794dcd0429bfbe4d6b60fdafb2ecd`, Perennial's pin) L53-54, L288-289:

```lean
def cinv (N : Namespace) (γ : GName) (P : IProp GF) : IProp GF :=
  inv N iprop(P ∗ excl γ ∨ own γ (1 : Qp))
...
theorem cancel (E : CoPset) {N : Namespace} {γ : GName} {P : IProp GF} (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ own γ (1 : Qp) ={E}=∗ ▷ P := by
```

Iris's Rocq original: `iris/base_logic/lib/cancelable_invariants.v` L26-27
(<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris/base_logic/lib/cancelable_invariants.v#L22-L27>).
Its fork-join handle is the plain escrow, `iris_heap_lang/lib/spawn.v` L31-36:

```coq
Definition spawn_inv (γ : gname) (l : loc) (Ψ : val → iProp Σ) : iProp Σ :=
  ∃ lv, l ↦ lv ∗ (⌜lv = NONEV⌝ ∨
                  ∃ w, ⌜lv = SOMEV w⌝ ∗ (Ψ w ∨ own γ (Excl ()))).

Definition join_handle (l : loc) (Ψ : val → iProp Σ) : iProp Σ :=
  ∃ γ, own γ (Excl ()) ∗ inv N (spawn_inv γ l Ψ).
```

## Rocq (Grove): exactly-once RPC and become-primary

`src/program_proof/grove_shared/erpc_lib.v` L92-106 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/grove_shared/erpc_lib.v#L92-L106>

```coq
Local Definition RPCRequest_inv γrpc γreq (PreCond : iProp Σ) (PostCond : R -> iProp Σ) (req:eRPCRequestID) : iProp Σ :=
   "#Hlseq_bound" ∷ req.(Req_CID) fm[[γrpc.(cseq)]]> int.nat req.(Req_Seq) ∗
    ( (* Initialized, but server has not started processing *)
      "Hreply" ∷ (req.(Req_CID), req.(Req_Seq)) ↪[γrpc.(rc)] None ∗
               (own γrpc.(proc) (Excl ()) ∨ (* Server is processing this req *)
                own γreq.(pre) (Excl ()) ∗ PreCond (* Precondition is available *)
               ) ∨

      (* Server has finished processing; two sub-states for whether client has taken PostCond out *)
      req.(Req_CID) fm[[γrpc.(lseq)]]≥ int.nat req.(Req_Seq) ∗
        (own γreq.(post) (Excl ()) ∨
        (∃ (last_reply:R), (req.(Req_CID), req.(Req_Seq)) ↪[γrpc.(rc)]□ Some last_reply ∗
          (PostCond last_reply))
      )
    ).
```

Two escrows in one invariant: the client's precondition waits for the server
(which takes it with the `proc` token, once), and the postcondition waits for
the client (which trades `γreq.(post)` for it). Retransmissions find the frozen
reply but no resource.

`src/program_proof/simplepb/primary_protocol.v` L105-108:

```coq
Definition become_primary_escrow γsys γsrv epoch σ R : iProp Σ :=
  is_init_proposal γsys epoch σ ∗
  inv pbN (R ∨ is_tok γsrv epoch)
```

The resource needed to act as primary in `epoch` is released once, to the
holder of the server's per-epoch token (`own_escrow_toks`, `tokens.md`).

## Lean (xv6iris): an escrowed view shift per disk write

xv6iris (`mit-pdos/xv6iris`, branch `lean`, commit
`5cb9df992c45829f6210b3e4176962d7b7a4c408`; research code, may need tightening),
`MachCSL/DiskPermit.lean` L88-93, L124-128:

```lean
/-- THE WRITE PERMIT (Rocq `disk_write_permit`). -/
def diskWritePermit (gd : Nat) (w : DiskWr) (Q : IProp GF) : IProp GF := iprop%
  ∀ (dk : Nat → BitVec 8) (n : Nat),
    startAuth n -∗ ⌜n = gd + 1⌝ -∗ diskFixedAuth dk -∗
    ▷ MachFixedGS.crashPred (hlc := hlc) (GF := GF) ={∅}=∗
      diskFixedAuth (wrApply w dk) ∗ ▷ MachFixedGS.crashPred (hlc := hlc) (GF := GF) ∗
      startAuth n ∗ Q
...
def spermAux (gd : Nat) (w : DiskWr) : Nat → List Nat → IProp GF → IProp GF
  | 0, _, Q => diskWritePermit gd none Q
  | n + 1, todo, Q => iprop(∀ i : Nat, ⌜i ∈ todo⌝ -∗
      diskWritePermit gd (wrSector w i) (spermAux gd w n (todo.erase i) Q))
```

The driver deposits, with each write request, a permit that the disk device
fires when a sector lands: it re-establishes the crash predicate over the new
disk image, in any sector order (so a torn block is covered), and is valid only
while its author's generation is live (`n = gd + 1`). See `durable-state.md`.

## Lean (etcd-grove): a crashed generation's WAL contents

`Proof/go_etcd_io/etcd/server/v3/storage/wal/Inv.lean` L3693-3695 (etcd-grove `lean` `3bf9787267d`):

```lean
def walInv (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) : IProp GF :=
  iprop(⌜W.roots = R⌝ ∗ inv walN iprop((∃ s : AbsDiskState, walInvBody (L := L) (W := W) C Mr R jr r s) ∨
    (crashed (hC := L.goose_crashGS) ∗ walCrashTok (W := W))))
```

The condition-guarded form: the contents can be taken only once the
generation has `crashed` (persistent, so it can be left behind), and only once
(`walCrashTok` is exclusive). Grove's lease (`leases.md`) is the same shape
with "real time passed the expiration" as the condition.
