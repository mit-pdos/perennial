# Ghost variable split in halves (fractions)

**Implementation aspect.** A data structure's real state sits behind a lock or
in an invariant, while its client needs to name "the abstract state" in specs
and update it in step with the code.

**Technique.** Allocate `ghostVar γ 1 σ` and split it: one half in the lock
invariant (next to the physical state), one half in the client's `own…`
predicate. Either half alone is read-only (`ghostVar_agree`); a change needs
both halves together (`ghostVar_update_halves`), which is exactly "the client
and the lock-holder agree". Use `dghostVar` (discardable fraction) when the
value should freeze into a persistent fact.

## Lean (Perennial): `Perennial/Ghost/GhostVar.lean`

L20-21, L113-115:

```lean
def ghostVar (γ : GName) (q : Qp) (a : A) : IProp GF :=
  own γ (Frac.mk q (encodeO a))
...
theorem ghostVar_update_halves (b : A) (γ : GName) (a1 a2 : A) :
    ⊢ ghostVar (GF := GF) γ (1 : Qp).half a1 -∗ ghostVar γ (1 : Qp).half a2 ==∗
      ghostVar γ (1 : Qp).half b ∗ ghostVar γ (1 : Qp).half b :=
```

`Perennial/Ghost/DGhostVar.lean` (`dghostVar`, `dghostVar_persist`),
`Perennial/IrisLib/DFractional.lean` (`DFractional`), and iris-lean's
`Fractional` (`Iris/Iris/BI/Lib/Fractional.lean`) for splitting predicates.

## Lean (Perennial): a stack behind a `sync.Mutex`

`Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/channel/elimination_stack/Base.lean`:

```lean
def ownLockedStack (γ : GName) (σ : List GoString) : IProp GF :=
  ghostVar γ (1 : Qp).half σ
...
def isLockedStack (s : Loc) (γ : GName) : IProp GF :=
  iprop("#Hmu" ∷ (∃ γm, sync.isMutex γm (s.[LockedStack, go!"mu"])
      iprop(∃ (stack_sl : GoSlice) (stack : List GoString),
        "stack" ∷ s.[LockedStack, go!"stack"] ↦ stack_sl ∗
        "Hsl" ∷ stack_sl ↦* stack ∗
        "Hcap" ∷ ownSliceCap GoString stack_sl (DFrac.own 1) ∗
        "Hauth" ∷ ghostVar γ (1 : Qp).half stack.reverse)) ∗
    "_" ∷ True)
```

The lock invariant's `"Hauth"` half is tied to the slice contents; the
client's `ownLockedStack γ σ` is the other half. `Push`, holding the lock,
combines the two halves and updates both to the new stack.

## Lean (etcd-grove): handing a half across threads

`Proof/go_etcd_io/etcd/server/v3/etcdserver/WinTieChan.lean` L37-39 (etcd-grove `lean` `3bf9787267d`):

```lean
def srvChan (γA : ApplyNames) (γw : GName) : apply.KChan GF :=
  ⟨ApplyState, fun s => iprop(ghostVar γA.st (1 : Qp).half s ∗ ⌜s.pending = true⌝ ∗ unbumpWit γw),
   fun pend s => iprop(ghostVar γA.st (1 : Qp).half s ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw))⟩
```

The apply thread's half of the apply-protocol state goes out with an entry in
flight (`pending = true`) and comes back, with a witness of whether the commit
bumped the index. Fractions can be split further when more than two parties
hold a share: `claimHalf` (`etcdserver/apply/InvUber.lean` L472) splits a half
as `⅜ + ⅛` to park the `⅛` with another protocol until it is needed.
