# Saved predicates: a postcondition chosen at run time, fulfilled elsewhere

**Implementation aspect.** A client submits a request (a proposal, a read, an
RPC) whose result another thread or node produces later; the proof must give
the client a postcondition it chose, but the invariant that sees the result
cannot mention the client's `Q` directly (it would be impredicative or not
known at allocation).

**Technique.** At submission, allocate `savedPredOwn γ □ Q` and register `γ`
under the request in a ghost map. Whoever completes the request finds `γ`,
proves `Q x` for the result, and the client recovers its own `Q` by
`saved_pred_agree` (which costs a later: have a later credit or a step ready).

## Lean (Perennial): `Perennial/Ghost/SavedProp.lean`

L103-104, L230-231, L287-288:

```lean
def savedPropOwn (γ : GName) (dq : DFrac) (P : IProp GF) : IProp GF :=
  savedAnythingOwn γ dq (Later.next P)
...
def savedPredOwn (γ : GName) (dq : DFrac) (Φ : A → IProp GF) : IProp GF :=
  savedAnythingOwn γ dq (savedPredFn Φ)
...
theorem saved_pred_agree (γ : GName) (dq1 dq2 : DFrac) (Φ Ψ : A → IProp GF) (x : A) :
    ⊢ savedPredOwn γ dq1 Φ -∗ savedPredOwn γ dq2 Ψ -∗ ▷ (Φ x ≡ Ψ x) := by
```

`Perennial/Algebra/AuthProp.lean` (`ownApropAuth`, `ownApropFrag`) builds an
authoritative "bag of propositions" from a ghost map of saved-prop names.

## Lean (etcd-grove): raft proposals carry the proposer's result predicate

`Proof/go_etcd_io/raft/v3/Protocol/GhostState.lean` L1217-1218 (etcd-grove `lean` `3bf9787267d`):

```lean
/-- **`d` is registered with the result predicate `Q`** (2026-10-21; persistent): the client's
handle on `d`, from `prop_register`. Every proposal of `d` takes an update with this `Q`, and
every committed occurrence of `d` gives `□ Q` of the log before it (`prop_collect`). -/
def propIs (γ : RaftNames) (d : List w8) (Q : List EntryM → IProp GF) : IProp GF :=
  iprop(∃ p : PropRec, d ↪[γ.reProps]□ p ∗ savedPredOwn p.1 DFrac.discard Q)
```

The proposal's data `d` keys a ghost map whose value names a saved predicate.
When the entry commits, the raft invariant proves `□ Q` of the log prefix
before it, without knowing which client or which `Q`.

## Rocq (Grove, MultiPaxos): helping invariant with saved props

`src/program_proof/mpaxos/definitions.v` L134-147 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/mpaxos/definitions.v#L134-L147>

`is_helping_inv` keeps `saved_prop_own γprop DfracDiscarded Φ` per log entry, so
the client's postcondition is fired for every committed prefix (see `helping.md`).

## Rocq (Iris)

`iris/base_logic/lib/saved_prop.v` L232-234 (Iris mirror `9ef17a3`):
<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris/base_logic/lib/saved_prop.v#L232-L234>

```coq
Definition saved_pred_own `{!savedPredG Σ A}
    (γ : gname) (dq : dfrac) (Φ : A → iProp Σ) :=
  saved_anything_own (F := A -d> ▶ ∙) γ dq (Next ∘ Φ).
```

Grove's RPC specs use the same trick one level up: a handler's spec is a
`savedSpecO` (`src/base_logic/lib/saved_spec.v`), so a host's RPC table maps
ids to saved specs (`dist-messages.md`).
