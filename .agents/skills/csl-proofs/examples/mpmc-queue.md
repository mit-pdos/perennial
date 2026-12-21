# Ticket-based MPMC queue: a dequeue that arrives before its enqueue

**Implementation aspect.** In folly's MPMC queue, enqueuers and dequeuers
take tickets with fetch-and-add; ticket `n` maps to slot `n mod q`, and a turn
sequencer orders the slot's uses (turn `2n` for enqueue `n`, `2n+1` for
dequeue `n`). A dequeuer may take ticket `n` before the enqueuer with ticket
`n` has arrived: it has reserved the slot, waits, and completes once the
enqueuer has filled it. Its linearization point is therefore the enqueuer's
step.

**Technique.** (Refinement proof against a coarse-grained queue, ReLoC.)
Per slot, the turn sequencer's resource for odd turns carries the value with
the resource `R` the dequeuer will get. Globally, a dequeuer whose ticket is
ahead of every enqueue **deposits its specification thread** (its "run the
abstract dequeue" obligation, `refines_right id (CG_dequeue …)`) in the
invariant; the enqueuer with that ticket later runs that spec thread as part
of its own step: an external linearization point, the refinement analogue of
firing a deposited atomic update (`helping.md`). An "I came first" token per
ticket says which of the two arrived first.

Paper: Vindum, Frumin, Birkedal, "Mechanized Verification of a Fine-Grained
Concurrent Queue from Meta's Folly Library", CPP 2022,
<https://cs.au.dk/~birke/papers/mpmc-queue.pdf>. Proof: ReLoC,
`theories/examples/folly_queue/` (upstream `gitlab.mpi-sws.org/iris/reloc`;
verified on the GitHub mirror at commit `d9cb8f89e83daa7a0385d303171296da5343d8be`).

## Rocq: the per-slot turn-sequencer resource

`theories/examples/folly_queue/singleElementQueue.v` L63-74:
<https://github.com/zachary-kent/reloc/blob/d9cb8f89e83daa7a0385d303171296da5343d8be/theories/examples/folly_queue/singleElementQueue.v#L63-L74>

```coq
  Definition TSR R (ℓ : loc) (n : nat) : iProp Σ :=
    (if Nat.even n
     then ℓ ↦ NONEV
     else ∃ v, ℓ ↦ SOMEV v ∗ R ((n - 1) / 2) v)%I.

  Definition isSEQ (γ : gname) R (v : val) : iProp Σ :=
    ∃ ts (ℓ : loc), ⌜v = (ts, #ℓ)%V⌝ ∗ isTS γ (TSR R ℓ) ts.

  Definition enqueue_turns γ n := own γ (set_even_drop n).
  Definition dequeue_turns γ n := own γ (set_odd_drop n).
  Definition enqueue_turn γ n := own γ (set_singleton (2 * n)).
  Definition dequeue_turn γ n := own γ (set_singleton (2 * n + 1)).
```

The turn sequencer hands the resource of turn `n` to whoever owns turn `n`'s
token; after an even (enqueue) turn the cell is `SOME v` with `R`, which the
next odd (dequeue) turn takes. Turn tokens are sets of naturals, split one
ticket at a time.

## Rocq: the queue invariant with deposited spec threads

`theories/examples/folly_queue/refinement.v` L572-609:
<https://github.com/zachary-kent/reloc/blob/d9cb8f89e83daa7a0385d303171296da5343d8be/theories/examples/folly_queue/refinement.v#L572-L609>

```coq
  (* The i'th enqueue/push must add this to the invariant. *)
  Definition push_i A γl γt γm i : iProp Σ :=
    token γt i ∨
    (∃ id v vₛ, own γm (◯ {[ i := to_agree id ]}) ∗
                (refines_right id (of_val vₛ)) ∗
                A v vₛ ∗
                ghost_list_pointsto γl i v).

  Definition mpmcInv A γt γm γl q (ℓpop ℓpush ℓarr : loc) (SEQs : list seq)
    (xsᵢ : list val) (ℓs : loc) (lk : val) : iProp Σ :=
    ∃ (popTicket pushTicket : nat) (m : list val) (p : Qp) threads,
      ...
      (* Handling of external LP. *)
      (* The 'I-came-first' token *)
      tokens_from γt (popTicket `max` pushTicket) ∗ (* Keeps track of which tokens we own. *)
      (* Some pop operations has decided on a [j] and a [K]. *)
      own γm (● threads) ∗
      ⌜dom threads ⊆ set_seq 0 popTicket⌝ ∗
      (* Every push operation must show this for i. *)
      ([∗ set] i ∈ (set_seq 0 pushTicket), push_i A γl γt γm i) ∗
      (* When popTicket is greater than pushTicket the pop operation has left a
        spec thread resource. *)
      ([∗ set] i ∈ (set_seq pushTicket (popTicket - pushTicket)),
        ∃ id, own γm (◯ {[ i := to_agree id ]}) ∗ (refines_right id (CG_dequeue lk #ℓs #()))).
```

- For tickets `i` in `[pushTicket, popTicket)`, a dequeuer is waiting: its spec
  thread `refines_right id (CG_dequeue …)` is in the invariant, registered
  under `i` in `γm`.
- `push_i`: what each enqueue `i` leaves in the invariant: the ticket's "I
  came first" token, or a finished spec thread `refines_right id (of_val vₛ)`
  of the dequeuer registered under `i`, with the enqueued value `v` related to
  the spec value `vₛ` by `A`: the enqueuer ran that dequeuer's abstract
  operation, and the dequeuer picks the result up.

No Go/Lean equivalent in Perennial yet; the closest Lean shape is the
elimination stack's `RcvPending` state (a waiting popper's AU in the channel
invariant), `helping.md`.
