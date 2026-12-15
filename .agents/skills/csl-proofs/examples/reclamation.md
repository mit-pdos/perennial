# Memory reclamation: hazard pointers and RCU

**Implementation aspect.** A reader proceeds without a lock while writers
replace the pointer and free the old object later: the reader announces what
it is reading (a hazard pointer, or an RCU read-side critical section), and
the writer only frees an object once no announced reader can still reach it.

**Technique.** Separate the object's *content* from the *right to access it*.
A shared invariant per object holds its points-to and its client resource `R`
while it is `Managed`; `retire` consumes `Managed` (the object is unlinked, but
its memory stays until the reclamation scheme frees it). A reader holds a
protection token (`Shield … Validated` for hazard pointers, an activated
`Guard` for RCU) that is only obtainable while the object is still managed,
and that grants invariant-like access to the content until it is dropped. The
reclamation scheme's own invariant guarantees no free happens while a token
exists. Clients never see the reclamation state.

Go has a garbage collector, so goose code does not free memory and this
pattern has no Lean Perennial instance; it is listed for completeness.

Paper: Jung, Lee, Choi, Kim, Park, Kang, "Modular Verification of Safe Memory
Reclamation in Concurrent Separation Logic", OOPSLA 2023,
<https://2023.splashcon.org/details/splash-2023-oopsla/61/Modular-Verification-of-Safe-Memory-Reclamation-in-Concurrent-Separation-Logic>.
Proofs: <https://github.com/kaist-cp/smr-verification> (commit `53fdc1648c17c5527c2499ed0ad10d55c01e1344`).
Follow-up for relaxed memory: Jung, Park, Lee, Yeon, Kang, "Verifying General
Purpose RCU for Reclamation in Relaxed Memory Separation Logic", PLDI 2025,
<https://iris-project.org/pdfs/2025-pldi-weak-smr.pdf>.

## Rocq: hazard pointers

`theories/hazptr/spec_hazptr.v` L86-101, L147-153:
<https://github.com/kaist-cp/smr-verification/blob/53fdc1648c17c5527c2499ed0ad10d55c01e1344/theories/hazptr/spec_hazptr.v#L86-L153>

```coq
Definition shield_protect_spec' : Prop :=
  ∀ E γd d s s_st (a : loc) dq,
  ↑(mgmtN N) ⊆ E →
  IsHazardDomain γd d -∗
  Shield γd s s_st -∗
  ...
  <<{ ∀∀ (pa : option blk) γ_p size_i R,
      a ↦{dq} #(oblk_to_lit pa) ∗
      if pa is Some p then
        ▷ Managed γd p γ_p size_i R
      else True }>>
    shield_protect #s #a @ E,∅,↑(mgmtN N)
  <<{ a ↦{dq} #(oblk_to_lit pa) ∗
      if pa is Some p then
        Managed γd p γ_p size_i R ∗ Shield γd s (Validated p γ_p R size_i)
      else
        Shield γd s Deactivated |
...
Definition hazard_domain_retire_spec' : Prop :=
  ∀ E γd d R p γ_p (s : nat),
  ↑N ⊆ E →
  IsHazardDomain γd d -∗
  {{{ Managed γd p γ_p s R }}}
    hazard_domain_retire #d #p #s @ E
  {{{ RET #(); True }}}.
```

`shield_protect` is logically atomic against the client's own invariant
(which owns the shared pointer `a` and the `Managed` of what it points to): at
the read of `a`, the shield becomes `Validated` for exactly that block. The
client's data structure keeps `Managed` in its invariant until it unlinks and
retires the block.

## Rocq: RCU (epoch-based)

`theories/ebr/spec_rcu_simple.v` L79-85:
<https://github.com/kaist-cp/smr-verification/blob/53fdc1648c17c5527c2499ed0ad10d55c01e1344/theories/ebr/spec_rcu_simple.v#L79-L85>

```coq
Definition guard_acc' : Prop :=
  ∀ R E γd γg g p γ_p size_i,
  ↑(ptrN N p) ⊆ E →
  NodeInfo γd γg p γ_p size_i R -∗
  Guard γd g (Activated γg) ={E,E∖↑(ptrN N p)}=∗
  ∃ lv, ⌜length lv = size_i⌝ ∗ p ↦∗ lv ∗ ▷ R p lv γ_p ∗ Guard γd g (Activated γg) ∗
  (∀ lv', ⌜length lv = length lv'⌝ ∗ p ↦∗ lv' ∗ ▷ R p lv' γ_p ={E∖↑(ptrN N p),E}=∗ True).
```

`NodeInfo` (persistent) says the node was managed when the critical section
`γg` started; with the activated guard of that section, the reader can open
the node's content like an invariant even if a writer has since retired it.
