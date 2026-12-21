# Helping: one thread completes another's operation

**Implementation aspect.** One thread completes another thread's operation,
and the operation's linearization point is a step of the *helper*, not of the
thread that called it: a popper that meets a pusher in an elimination array
performs both, an RDCSS reader finishes a pending descriptor, a queue slot is
completed by whoever arrives.

**Technique.** Give the operation a logically atomic spec (an atomic update,
AU, of the abstract state; `logical-atomicity.md`). When the operation becomes
visible to other threads (an offer, a descriptor, a pending slot), its caller
**deposits its AU in an invariant**. A helper that completes it opens the
invariant, fires the AU at its own step (committing the helpee's
linearization point), and leaves the AU's result (the helpee's postcondition,
`Q`/`Φ`) in the invariant in exchange. The helpee gets its result back by
presenting an exclusive token it kept: that is an escrow (`escrow.md`).
Firing a stored AU costs a later: pay it with a later credit (`£ 1`,
`lc_fupd_elim_later`) or a program step. When *which* thread wins is decided
later than the step where it must be known, add a prophecy (`prophecy.md`).

## Lean (Perennial): the elimination stack over a Go channel

Go code: `goose/testdata/examples/channel/elimination_stack/elimination_stack.go`
(`Push` offers its value on an unbuffered channel for 10µs, then falls back
to the locked stack; `Pop` likewise receives). Proof:
`Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/channel/elimination_stack/`.

Specs (`Perennial/Spec/github_com/mit_pdos/perennial/goose/testdata/examples/channel/elimination_stack/EliminationStack__Push.lean` L27-33): a
logically atomic update of `ownEliminationStack γ σ`:

```lean
abbrev github_com.mit_pdos.perennial.goose.testdata.examples.channel.elimination_stack.EliminationStack.Push.spec : Prop :=
  ∀ (v : GoString) (γ : EliminationStackNames) (s : Loc) (N : Namespace),
    ⊢ ∀ Φ : val → IProp GF,
      iprop(isPkgInit (PROP := IProp GF) pkg ∗ isEliminationStack s γ N) -∗
      (|={⊤ \ ↑N,∅}=> ∃ σ, ownEliminationStack γ σ ∗
        (ownEliminationStack γ (v :: σ) ={∅,⊤ \ ↑N}=∗ Φ #())) -∗
      WP (App (Val (s @!! go.GoType.PointerType EliminationStack.ty @!! go!"Push")) (Val #v)) {{ Φ }}
```

The invariant, `Base.lean` L106-130: what the exchanger channel's state
carries.

```lean
abbrev ownExchangerInv (γ : EliminationStackNames) (N : Namespace)
    (exstate : ChanState GoString) : IProp GF :=
  iprop(∃ (γs γr : GName),
    "Hsa" ∷ ghostVar γ.sGn (1 : Qp).half γs ∗ "Hra" ∷ ghostVar γ.rGn (1 : Qp).half γr ∗
    "Hexchanger" ∷ (match exstate with
      | .Idle => iprop(ghostVar γ.sGn (1 : Qp).half γs ∗ ghostVar γ.rGn (1 : Qp).half γr)
      | .SndPending v =>
          iprop((|={⊤ \ ↑N,∅}=> ∃ σ, ownEliminationStack γ σ ∗
                  (ownEliminationStack γ (v :: σ) ={∅,⊤ \ ↑N}=∗ token γs)) ∗
                ghostVar γ.rGn (1 : Qp).half γr)
      | .RcvPending =>
          iprop((|={⊤ \ ↑N,∅}=> ∃ σ, ownEliminationStack γ σ ∗
                  (∀ v σ', ⌜σ = v :: σ'⌝ → ownEliminationStack γ σ' ={∅,⊤ \ ↑N}=∗
                    ghostVar γr Qp.threeQuarters v)) ∗
                ghostVar γ.sGn (1 : Qp).half γs)
      | .SndCommit v => iprop(ghostVar γr Qp.threeQuarters v ∗ ghostVar γ.sGn (1 : Qp).half γs)
      | .RcvCommit => iprop(token γs ∗ ghostVar γ.rGn (1 : Qp).half γr)
      | _ => iprop(False)))

abbrev elimInv (γ : EliminationStackNames) (N : Namespace) : IProp GF :=
  iprop(∃ (stack : List GoString) (exstate : ChanState GoString),
    "Hls" ∷ ownLockedStack γ.lsGn stack ∗
    "Hauth" ∷ ghostVar γ.specGn (1 : Qp).half stack ∗
    "exchanger" ∷ ownChan γ.chGn GoString exstate ∗
    "Hexchanger" ∷ ownExchangerInv γ (N.@"inv") exstate)
```

- `SndPending v`: a pusher has offered `v`; the invariant holds the pusher's
  AU (`σ ↦ v :: σ`), whose result is not the pusher's `Φ` but a token
  `token γs`.
- A popper that receives it (`EliminationStack__Pop.lean`, case `SndPending
  v`, L137-150) fires the pusher's AU (`imod Hpush_au`), then its own (pop `v`),
  so the push and pop linearize together at the popper's receive, and moves
  the channel to `RcvCommit`, which holds the pusher's `token γs`.
- `RcvPending` is the mirror image: a popper waiting, its AU in the invariant,
  its result a three-quarter ghost variable carrying the popped value.
- The pusher's own `Φ` was escrowed at offer time: `alloc_push_help_token`
  (L143) makes an invariant `P ∗ token γs2 ∨ token γs` with `P := Φ #()`, so
  whoever holds `token γs` can trade it for `▷ Φ #()`; the pusher, finding
  `RcvCommit`, takes the token and then its `Φ`. Shown in `escrow.md`.

## Rocq (iris-examples): RDCSS, helping with a prophecy

iris-examples `theories/logatom/rdcss/rdcss.v`, commit `3d41590dff09a35d9f44ce8aec20ab8bca7673f6`
(verified on the GitHub mirror <https://github.com/JasonGross/iris-examples/blob/3d41590dff09a35d9f44ce8aec20ab8bca7673f6/theories/logatom/rdcss/rdcss.v#L243-L284>;
upstream is `gitlab.mpi-sws.org/iris/examples`). Paper: Jung et al., "The
Future is Ours: Prophecy Variables in Separation Logic", POPL 2020,
<https://plv.mpi-sws.org/prophecies/>.

L243-245, L262-264, L278-284:

```coq
  Definition pending_state P (n1 : val) (proph_winner : option proph_id) tid_ghost_winner l_n γ_a :=
    (P ∗ ⌜from_option (λ p, p = tid_ghost_winner) True proph_winner⌝ ∗
     rdcss_state_auth l_n n1 ∗ own_token γ_a)%I.
...
  Definition done_state Qn l_descr (tid_ghost_winner : proph_id) γ_t γ_a :=
    ((Qn ∨ own_token γ_t) ∗ (∃ vs, proph tid_ghost_winner vs) ∗
     (∃ v, l_descr ↦{# 1/2} v) ∗ own_token γ_a)%I.
...
  Definition descr_inv P Q p n l_n l_descr (tid_ghost_winner : proph_id) γ_t γ_s γ_a: iProp Σ :=
    (∃ vs, proph p vs ∗
      (own γ_s (Cinl $ Excl ()) ∗
       (l_n ↦{# 1/2} InjRV #l_descr ∗ ( pending_state P n (proph_extract_winner vs) tid_ghost_winner l_n γ_a
        ∨ accepted_state (Q n) (proph_extract_winner vs) tid_ghost_winner ))
       ∨ own γ_s (Cinr $ to_agree ()) ∗ done_state (Q n) l_descr tid_ghost_winner γ_t γ_a))%I.
```

The helper's step, L498-504 (L503 omitted):

```coq
      iInv descrN as (vs) "(>Hp & [(>Hs & >Hln' & [Pending | Accepted]) | [#Hs Done]])".
      + (* Pending: update to accepted *)
        iDestruct "Pending" as "[AU >(Hvs & Hn● & Token_a)]".
        iMod (lc_fupd_elim_later with "Hlc AU") as "AU".
        ...
        (* open and *COMMIT* AU, sync B location l_n and A location l_m *)
        iMod "AU" as (m' n') "[CC [_ Hclose]]".
```

`P` is the requester's AU, `Q` its result. Many threads race to complete the
descriptor; the prophecy `p` says which `CmpXchg` will win, and only that
thread (requester or helper) fires the AU (`pending` → `accepted`). In `done`,
`Qn ∨ own_token γ_t` is the escrow: the requester trades its `γ_t` for `Q`.

## Rocq (iris-examples): elimination stack and Herlihy–Wing queue

`theories/logatom/elimination_stack/stack.v` L134-140, L144-145 (same commit):

```coq
  Definition offer_inv (st_loc : loc) (γo : gname) (P Q : iProp) : iProp :=
    (∃ st : offer_state, st_loc ↦ #(offer_state_rep st) ∗
      match st with
      | OfferPending => P
      | OfferAccepted => Q
      | _ => own γo (Excl ())
      end)%I.
...
  Definition stack_push_au γs v Q : iProp :=
    AU <{ ∃∃ l, stack_content γs l }> @ ⊤ ∖ (↑N ∪ ↑atomic_heapN), ∅ <{ stack_content γs (v::l), COMM Q }>.
```

`theories/logatom/herlihy_wing_queue/hwq.v` L1221-1229: each slot moves from
`Pend` (holds the enqueuer's AU, its `Q` named by a saved prop) through `Help`
(a helper committed it: holds `▷ Q`) to `Done`:

```coq
Definition per_slot_own γe γs i d :=
  (slot_val_wit γs i (val_of d) ∗
  (if was_written d then slot_written_wit γs i else True) ∗
  match state_of d with
  | Pend γ => slot_pending_tok γs i ∗
              ∃ Q, saved_prop_own γ DfracDiscarded Q ∗ enqueue_AU γe (val_of d) Q
  | Help γ => slot_committed_wit γs i ∗ ∃ Q, saved_prop_own γ DfracDiscarded Q ∗ ▷ Q
  | Done   => slot_committed_wit γs i ∗ slot_token γs i
  end)%I.
```

## Distributed helping (Grove)

In MultiPaxos, the leader that commits a log entry fires the postcondition of
the client that proposed it: `is_helping_inv` in
`src/program_proof/mpaxos/definitions.v` L134-147 (Perennial tag `sosp2023`),
quoted in `saved-predicates.md`. The folly queue's refinement proof does the
same with specification threads instead of AUs: `mpmc-queue.md`.
