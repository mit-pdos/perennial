---
name: csl-proofs
description: Index of concurrent separation logic (CSL) proof patterns from Iris and Perennial work (Grove, vMVCC, Tulip, GoJournal, DaisyNFS, iris-examples, ReLoC's folly queue, SMR/RCU, Aneris, xv6iris, etcd-grove), each keyed by the implementation aspect that makes code hard to verify and the technique that handled it, with real invariant and spec fragments in Rocq and Lean. Use when designing or writing an Iris/Perennial proof of concurrent or distributed Go code and choosing an invariant or spec shape - ghost state (auth/frag maps, mono lists, tokens, saved predicates, fractions), logical atomicity (AU, atomic updates), prophecy variables, helping, escrow and cancelable invariants, lock invariants, channels, leases, epochs, quorums, message predicates, durable state and crash invariants, linearizability via histories, refinement, later credits, sealed APIs - or when asked for an "Iris proof pattern" or "CSL proof".
---

# CSL proof patterns: an index

Each entry names **what the code does that makes it hard** and **the
technique that verified it**, and links an example file in `examples/` with
the real definitions (invariants, ghost state, the key spec), copied from the
public proofs with paths and lines, Lean first where a Lean version exists.
Start from the implementation aspect closest to your code, read the example,
copy the *shape*.

Sources and pinned versions are listed at the end. Paths without a repository
are in this repository (Perennial, branch `lean`).

## Ghost-state toolkit

- **Ghost map (auth/frag).** *Code:* a table behind a lock or invariant, of
  which threads own or remember single entries. *Technique:* `ghostMapAuth`
  in the invariant, `k ↪[γ] v` (owned or `□`) handed out; freeze an entry to
  make it a permanent fact. → [examples/ghost-map.md](examples/ghost-map.md)
- **Monotone lower bounds.** *Code:* a log, term, epoch or counter only grows,
  and readers rely on what they saw after letting go. *Technique:* authority
  with the real value, persistent lower bounds (`monoListLbOwn`,
  `monoNatLbOwn`) that can be copied into messages. →
  [examples/mono-lower-bounds.md](examples/mono-lower-bounds.md)
- **Ghost variable in halves.** *Code:* a structure's state is behind a lock
  but specs must name its abstract value. *Technique:* half `ghostVar` in the
  lock invariant, half in the client's predicate; update both together. →
  [examples/ghost-var-halves.md](examples/ghost-var-halves.md)
- **Exclusive tokens.** *Code:* something may happen at most once, or only
  one party may act. *Technique:* `token γ`, kept in the "not yet" branch and
  exchanged for the step; one per key in a ghost map. →
  [examples/tokens.md](examples/tokens.md)
- **Saved predicates.** *Code:* a client's request is completed by another
  thread or node, which must establish a postcondition the client chose.
  *Technique:* register `savedPredOwn γ □ Q` under the request; the completer
  proves `Q`, the client recovers it by agreement. →
  [examples/saved-predicates.md](examples/saved-predicates.md)

## Invariants and ownership

- **Invariants and nesting.** *Code:* lock-free atomics; short-lived shared
  objects (descriptors, offers) inside a long-lived structure. *Technique:*
  `inv N P` opened around one atomic step, one namespace per invariant, a
  fresh per-object invariant kept inside the outer one. →
  [examples/invariants.md](examples/invariants.md)
- **Lock invariants.** *Code:* state touched only under `sync.Mutex`, whose
  implementation hands the lock directly to a waiter in starvation mode.
  *Technique:* `isMutex γ m R`/`ownMutex`; inside, `tok ∗ R` in the invariant
  while the lock bit is clear, `R` in transit during a handoff. →
  [examples/lock-invariant.md](examples/lock-invariant.md)
- **Escrow and cancelable invariants.** *Code:* a producer leaves a resource
  (a result, a reply, a crashed generation's state) for a consumer that comes
  later. *Technique:* `inv N (P ∨ tok)`: `P` taken once, by presenting the
  token; variants guarded by a condition, cancelable, or holding a view shift
  (permit). → [examples/escrow.md](examples/escrow.md)
- **Ownership through channels.** *Code:* a goroutine sends a value and stops
  touching what it refers to. *Technique:* atomic channel spec over
  `ownChan γ V s`; an idiom's invariant says what each channel state carries
  (`chanBagInv`); replies nest a handoff channel. →
  [examples/channels.md](examples/channels.md)
- **Bounded resources.** *Code:* counters that overflow and stocks (reader
  slots) that run dry only in impossible executions; abandoned goroutines.
  *Technique:* thread tokens, thread pools lending a copy per thread token,
  time receipts. → [examples/bounds-tokens.md](examples/bounds-tokens.md)

## Linearizability

- **Logical atomicity.** *Code:* a multi-step operation must appear to take
  effect at one instant, and clients keep their own invariants in step.
  *Technique:* specs that take an atomic update (`AU`, or Perennial's
  plain-fupd `<<{ }>>` form), fired at the linearization point; persistent AUs
  for requests applied many times. →
  [examples/logical-atomicity.md](examples/logical-atomicity.md)
- **Prophecy variables.** *Code:* whether a step is the linearization point
  depends on a later event (a later commit, a later random choice, a CAS race).
  *Technique:* `NewProph` early, `Resolve` at the decision; fire the AU early
  iff the prophecy says so; a library-wide prophecy of future actions in the
  invariant (vMVCC). → [examples/prophecy.md](examples/prophecy.md)
- **Helping.** *Code:* one thread completes another's operation; the
  linearization point belongs to the helped thread. *Technique:* the helpee
  deposits its AU in an invariant; the helper fires it at its own step, pays
  the later with `£ 1`, and leaves the result in an escrow the helpee redeems
  with its token. → [examples/helping.md](examples/helping.md)
- **Ticket queue (folly MPMC).** *Code:* a dequeuer may take a slot's ticket
  before the enqueuer has filled it, and completes on the enqueuer's step.
  *Technique:* per-slot turn-sequencer resources; the early dequeuer deposits
  its specification thread, the enqueuer runs it (external linearization
  point). → [examples/mpmc-queue.md](examples/mpmc-queue.md)
- **Ghost history log.** *Code:* clients record call/return times for an
  offline linearizability checker (porcupine). *Technique:* each AU appends
  `(client, op, τ)` to a ghost log under a monotone clock; the invariant says
  the model runs the log, sorted by `τ`. →
  [examples/history-linearizability.md](examples/history-linearizability.md)
- **Later credits.** *Code:* one step must open several later-guarded things
  (stored AUs, saved predicates), or the opening happens in another thread's
  step or at a crash. *Technique:* collect `£ n` from earlier steps and spend
  one per later (`lc_fupd_elim_later`); specs state the credits they hand out
  or need. → [examples/later-credits.md](examples/later-credits.md)

## Distributed protocols

- **Message predicates.** *Code:* nodes act on messages that may be dropped,
  delayed, reordered or duplicated. *Technique:* a persistent predicate per
  message, stated with the protocol's monotone ghost state; owned parts
  delivered at most once. → [examples/dist-messages.md](examples/dist-messages.md)
- **Protocol ghost state across nodes.** *Code:* nodes accept entries only from
  the current epoch's leader; an entry is decided once replicas accepted it.
  *Technique:* per-node, per-epoch authorities (epoch, accepted log, votes);
  a system invariant over their lower bounds (`committed_by`,
  `old_proposal_max`). →
  [examples/dist-protocol-ghost.md](examples/dist-protocol-ghost.md)
- **Quorums.** *Code:* decided means acknowledged by a majority; a later
  majority (election, read) must see it. *Technique:* commit as a conjunction
  of per-replica lower bounds over a quorum; one pure intersection lemma. →
  [examples/dist-quorum.md](examples/dist-quorum.md)
- **Leases.** *Code:* a leader serves reads (or keeps a key alive) from local
  state while it holds a time-bounded lease. *Technique:* real time as a
  global mono counter read at clock calls; the promise a monotone expiration;
  the resource in `R ∨ time_lb expiration ∗ tok`. →
  [examples/leases.md](examples/leases.md)
- **Crash plus distribution.** *Code:* a replica restarts from disk; its
  votes and acknowledgements must survive. *Technique:* the node's protocol
  ghost authority is owned by its durable file's invariant (the file encodes
  the state, or replays to it), recovered at boot. →
  [examples/crash-distribution.md](examples/crash-distribution.md)

## Durability

- **Durable state and crash invariants.** *Code:* writes go through a cache;
  a crash keeps the disk, maybe a torn write or a prefix of the synced log;
  restart code rebuilds from it. *Technique:* durable authority in a layer
  that survives crashes, volatile state per generation; the invariant over
  what is on disk (crash candidates, a pure recovery function); monotone
  "durable up to" bounds; `P ∨ crashed ∗ tok` across generations. xv6iris
  (research code) is the primary source. →
  [examples/durable-state.md](examples/durable-state.md)

## Specs and structure

- **Refinement and simulation.** *Code:* an optimized or distributed
  implementation of a simple model (raft's protocol, transactions as atomic
  blocks). *Technique:* abstract state as ghost state, a refinement lemma per
  concrete step; or specification threads driven at linearization points. →
  [examples/refinement.md](examples/refinement.md)
- **Memory reclamation (hazard pointers, RCU).** *Code:* readers proceed
  without a lock while writers unlink and later free objects. *Technique:*
  `Managed` objects, protection tokens (`Shield`, `Guard`) granting
  invariant-like access; retire consumes `Managed`. (Go is garbage-collected:
  no Perennial instance.) → [examples/reclamation.md](examples/reclamation.md)
- **Abstract predicates and sealed APIs.** *Code:* clients must not depend on
  a package's invariant, which changes. *Technique:* export predicates, specs
  and laws; seal bodies (`@[irreducible]` + `_unseal`, `@[no_expose]`); a new
  fact is a new law. → [examples/sealed-apis.md](examples/sealed-apis.md)

## Sources

| source | repository, version | proofs |
|---|---|---|
| Perennial (Lean) | this repository, `lean` | public |
| iris-lean | `leanprover-community/iris-lean` `40e6418` (Perennial's pin) | public |
| Grove, GoJournal, DaisyNFS (GoTxn), vMVCC (Rocq) | `mit-pdos/perennial` tag `sosp2023` (`820a2a9`); the program proofs were removed from `master` in 2026 | public |
| Tulip | `mit-pdos/tulip-proof` `3c7d30e` | public |
| Iris (Rocq) | `rocq-iris/iris` (GitHub mirror of `gitlab.mpi-sws.org/iris/iris`) `9ef17a3` | public |
| iris-examples (RDCSS, elimination stack, Herlihy–Wing) | upstream `gitlab.mpi-sws.org/iris/examples`; quoted from GitHub mirror `JasonGross/iris-examples` `3d41590` | public |
| ReLoC, folly queue | upstream `gitlab.mpi-sws.org/iris/reloc`; quoted from GitHub mirror `zachary-kent/reloc` `d9cb8f8` | public |
| Actris | upstream `gitlab.mpi-sws.org/iris/actris`; quoted from GitHub mirror `sertel/actris` `858f21a` | public |
| SMR (hazard pointers, RCU) | `kaist-cp/smr-verification` `53fdc16` | public |
| Aneris | `logsem/aneris` `59ae379` | public |
| xv6iris | `mit-pdos/xv6iris` branch `lean` `5cb9df9` (research code) | in repository |
| etcd-grove | `mit-pdos/etcd-grove` branch `lean` `3bf9787` | in repository |

Papers, with links, are cited in the example files. Not covered for lack of
a verified public artifact path: Compass's (gpfsl) and Diaframe's file
paths, the Michael–Scott queue refinement's files.
