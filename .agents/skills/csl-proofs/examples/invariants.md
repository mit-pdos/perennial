# Invariants: namespaces, masks, nested per-object invariants

**Implementation aspect.** Shared state is accessed with atomic instructions
(CAS, atomic loads, a channel commit) and no lock; or a structure creates
short-lived shared objects (a descriptor, an offer, a request) whose protocol
lives only as long as the object, inside a long-lived structure.

**Technique.** An invariant `inv N P` may be opened around one atomic step,
removing `N` from the mask so it cannot be reopened. Give each invariant its
own namespace (`N.@"inv"`, `N.@"escrow"`) so nested openings are allowed and
the mask side conditions are disjointness facts. For per-object protocols,
allocate a fresh invariant per object and keep the (persistent) `inv` inside
the long-lived invariant's state for that object: **nested invariants**. When
the object's lifetime ends, either keep the invariant forever in a final state
(guarded by a token: `escrow.md`), or use a cancelable invariant.

## Lean (iris-lean): `inv`, allocation, access

`Iris/Iris/Instances/Lib/Invariants.lean` (iris-lean at
`40e6418437a794dcd0429bfbe4d6b60fdafb2ecd`) L34-35, L230-231, L255-256:

```lean
def inv (N : Namespace) (P : IProp GF) : IProp GF :=
  iprop(□ ∀ E, ⌜↑N ⊆ E⌝ → |={E, E \ ↑N}=> ▷ P ∗ (▷ P ={E \ ↑N, E}=∗ True))
...
theorem inv_alloc (N : Namespace) (E : CoPset) (P : IProp GF) :
    ⊢ ▷ P ={E}=∗ inv N P := by
...
theorem inv_acc {E : CoPset} {N : Namespace} {P : IProp GF} (Hsub : ↑N ⊆ E) :
    ⊢ inv N P ={E, E \ ↑N}=∗ ▷ P ∗ (▷ P ={E \ ↑N, E}=∗ True) := by
```

Proof mode: `iinv H with pat Hclose` (`docs/IRIS_PROOF_MODE.md`). Namespaces:
`Iris/Iris/Std/Namespaces.lean` (`nroot`, `.@`, `ndot_ne_disjoint`); a mask
side condition proved by disjointness, `Perennial/Proof/internal/sync/Base.lean`
L256-259:

```lean
theorem mask_mu_sema : (↑muN : CoPset) ⊆ ⊤ \ ↑semaN := by
  intro p hp
  rw [LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "mu" ≠ "sema") p ⟨hp, h⟩⟩
```

Non-atomic invariants (`Iris/Iris/Instances/Lib/NaInvariants.lean`) and
cancelable invariants (`CInvariants.lean`, `escrow.md`) are in iris-lean but
unused in Perennial so far: Perennial code uses `inv` and puts sequential
state under a `sync.Mutex` (`lock-invariant.md`).

## Lean (Perennial): two namespaces, one structure

`Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/channel/elimination_stack/Base.lean`:
`isEliminationStack` holds `inv (N.@"inv") (elimInv γ N)`, and each offer
allocates an escrow invariant at `N.@"escrow"` (`alloc_push_help_token`), which
the popper opens while it has `N.@"inv"` open (`helping.md`).

## Rocq (iris-examples): RDCSS's per-descriptor invariant inside the main one

`theories/logatom/rdcss/rdcss.v` L293-318, commit `3d41590dff09a35d9f44ce8aec20ab8bca7673f6`
(GitHub mirror <https://github.com/JasonGross/iris-examples/blob/3d41590dff09a35d9f44ce8aec20ab8bca7673f6/theories/logatom/rdcss/rdcss.v#L293-L318>; upstream `gitlab.mpi-sws.org/iris/examples`), comments trimmed:

```coq
  Definition rdcss_inv l_n :=
    (∃ (s : abstract_state),
       l_n ↦{# 1/2} (state_to_val s) ∗
       match s with
       | Quiescent n =>
           l_n ↦{# 1/2} (InjLV n) ∗ rdcss_state_auth l_n n
        | Updating l_descr l_m m1 n1 n2 p =>
           ∃ q Q tid_ghost_winner γ_t γ_s γ_a,
             ⌜val_is_unboxed m1⌝ ∗
             l_descr ↦{# 1/2 + q} (#l_m, m1, n1, n2, #p)%V ∗
             inv descrN (descr_inv (rdcss_au Q l_n l_m m1 n1 n2) Q p n1 l_n l_descr tid_ghost_winner γ_t γ_s γ_a) ∗
             l_m ↦_(λ _, True) □
       end)%I.
```

While the main location points to a descriptor, the main invariant carries
that descriptor's invariant (persistent, so any reader gets a copy); the
descriptor's invariant outlives the `Updating` state, ending in `done`
(`helping.md`). Owning more than half of `l_descr` rules out ABA.
