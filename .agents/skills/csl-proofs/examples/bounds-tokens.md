# Bounded resources: thread tokens, thread pools, time receipts

**Implementation aspect.** Go code relies on counters that would overflow or
on finite stocks that would run dry only in an impossibly long or wide
execution: an `RWMutex` admits at most 2^30 readers, a `WaitGroup` counter is
an `int32`, an index is a `uint64` incremented once per request. A goroutine
that is abandoned while holding a reader slot would leak it forever.

**Technique.** Make the bound a resource. The adequacy theorem fixes a bound
on live threads (`threadBound`) and on steps (`receiptBound`), and the logic
hands out exclusive tokens that witness them:
- **thread tokens** (`threadTok`): one per live goroutine, given by `Fork`, given
  back at exit; `T` tokens together are contradictory;
- **thread pools**: a structure with a finite stock `R` (reader slots) lends a
  copy to whoever brings a thread token, and takes it back with the copy, so
  copies out < live threads < `T`; a goroutine holds its token, not a slot,
  between critical sections, so abandoning it leaks nothing;
- **time receipts** (`⧗ n` exclusive, `⧖ n` persistent): one per counted step,
  so a counter incremented once per step stays below `receiptBound`.
The owner of the lock or counter turns these into its own invariant; specs in
between take only a `threadTok` and the owner's handle.

## Lean (Perennial): tokens, receipts, pools

`Perennial/GooseLang/Threads.lean` L131-134, `Perennial/GooseLang/Lifting.lean` L2018-2020:

```lean
def threadToks (n : Nat) : IProp GF := threadToksFrom 0 n

/-- One thread token: a live thread. -/
abbrev threadTok : IProp GF := threadToks 1
```

```lean
theorem wp_fork_tok (e : Expr) (Φ : val → IProp GF) :
    ⊢ ▷ (threadTok -∗ WP e @ s; ⊤ {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }} ∗ Φ #()) -∗
      WP (Fork e) @ s; E {{ Φ }} := by
```

`Perennial/GooseLang/Receipts.lean` L77-78, L86-87:

```lean
def preceipt (n : Nat) : IProp GF :=
  iprop(monoNatLbOwn hR.receiptLbName n ∗ ⌜n < hR.receiptBound⌝)
...
def receipt (n : Nat) : IProp GF :=
  iprop(∃ ks : List Nat, ⌜ks.length = n⌝ ∗ receiptToks ks)
```

`Perennial/Proof/ThreadPool.lean` L63-71:

```lean
/-- The pool's invariant: `b` copies lent out, backed by their borrowers' thread tokens and
counted by `ownTokAuth γ b`, and `m` copies left, with `threadBound GF ≤ b + m + 1`. -/
def poolInv (γ : GName) (R : IProp GF) : IProp GF :=
  iprop(∃ (b m : Nat), ownTokAuth γ b ∗ threadToks b ∗
    ([∗list] _x ∈ List.replicate m (), R) ∗ ⌜threadBound GF ≤ b + m + 1⌝)

/-- A pool of copies of `R`, any of which a thread token borrows. -/
def isThreadPool (N : Namespace) (γ : GName) (R : IProp GF) : IProp GF :=
  inv N (poolInv γ R)
```

The header of `ThreadPool.lean` explains why the pool cannot run dry; it also
has a cancelable form (`isThreadPoolC`) and levels (`isThreadPoolL`: a thread
token is `T` levels, so one thread can hold a loan from several pools).
Docs: `docs/PERENNIAL_PROOF_REFERENCE.md` §5 "Time receipts", "Thread tokens";
tests `Perennial/ProgramLogic/ThreadTokensTest.lean`, `TimeReceiptsTest.lean`.
Paper (receipts): Mével, Jourdan, Pottier, "Time credits and time receipts in
Iris", ESOP 2019.

## Lean (etcd-grove): the backend's reader slots

`Proof/go_etcd_io/etcd/server/v3/storage/backend/RdPool.lean` L127-128 (etcd-grove `lean` `3bf9787267d`):

```lean
def rdPool (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(∃ γp : GName, threadPool.isThreadPoolL rdPoolNs 0 γp (rdTok (GF := GF) γ P b))
```

A read borrows one `rdTok` (a slot of the read transaction's `RWMutex`, of
`txMu`, and a reader's budget token) with its thread token and returns it
after; a reader goroutine holds only its thread token between reads.
etcd-grove's `notes/bounds-plan.md` states the rule (bounds are reasoned
about where they are owned).
