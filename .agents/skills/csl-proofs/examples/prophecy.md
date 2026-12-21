# Prophecy variables: linearization points that depend on the future

**Implementation aspect.** Whether a step is an operation's linearization
point depends on something that happens later: a transaction's read linearizes
at its timestamp only if the transaction later commits (vMVCC); a `GetAny`
returns one of two reads chosen afterwards; an RDCSS helper commits only if
its `CmpXchg` will win.

**Technique.** Create a prophecy at the start of the operation (`NewProph`)
and resolve it at the deciding step (`Resolve`) with the outcome. At the
earlier step, the proof reads the prophesied list (`proph p pvs`): if the
prophecy says "this one counts", fire the caller's atomic update now;
otherwise keep it. Resolution makes `pvs = v :: pvs'`, which rules out the
mismatched case. When the outcome is a sequence of global events, keep the
prophecy in the invariant (vMVCC's `future` list of actions) and state the
invariant against both the past and the future.

In Go code verified with goose, the prophecy operations are added by a
**prophecy patch** that only adds `NewProph`/`Resolve*` on read-only
expressions (the Go package `github.com/mit-pdos/perennial/proph`, or goose's
`primitive`).

## Lean (Perennial): the primitives

`Perennial/GooseLang/Lifting.lean` L2195-2197, L2226-2229:

```lean
theorem wp_new_proph :
    {{ (True : IProp GF) }} NewProph @ s; E
    {{ (pvs : List val) (p : proph_id), RET #p; proph p pvs }}
...
theorem wp_resolve_proph (p : proph_id) (pvs : List val) (v : val) (Hv : v.isPanic = false := by simp) :
    {{ proph (GF := GF) p pvs }} (ResolveProph (Val #p) (Val v)) @ s; E
    {{ (pvs' : List val), RET #(); ⌜pvs = v :: pvs'⌝ ∗ proph p pvs' }}
```

Go-level specs: `Perennial/Spec/github_com/mit_pdos/perennial/proph/`
(`NewProph.spec`, `ProphId.ResolveBool.spec`, ...); the Go package is `proph/`.
iris-lean's prophecy map: `Iris/Iris/BI/Lib/ProphMap.lean` (`proph`,
`ProphMap.resolve_proph`).

## Lean (etcd-grove): `GetAny`, fire at the first read or the second

Go code (`examples/goose/prophkv/prophkv.go`) with its prophecy patch
(`etc/proph-patches/prophkv/01-getany-choice.patch`, its comment omitted), etcd-grove `lean` `3bf9787267d`:

```go
func GetAny(kv *KV, k string) string {
	prophFirst := primitive.NewProph()
	v1 := kv.Get(k)
	v2 := kv.Get(k)
	r := primitive.RandomUint64()
	prophFirst.ResolveBool(r%2 == 0)
	if r%2 == 0 {
		return v1
	}
	return v2
}
```

Spec (`Spec/github_com/mit_pdos/etcd_grove/examples/goose/prophkv/GetAny.lean`):

```lean
abbrev GetAny.spec : Prop :=
  ∀ (kv : Loc) (γ : GName) (k : GoString) (Q : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.goose.prophkv ∗
      isKV kv γ ∗
      AU <{ ∃∃ (m : GMap GoString GoString), kvState γ m }> @ ⊤, ∅
        <{ kvState γ m, COMM Q ((m !! k).getD go!"") }> }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.goose.prophkv.GetAny)) (Val #kv))
      (Val #k))
  {{ (r : GoString), RET #r; Q r }}
```

Proof (`Proof/github_com/mit_pdos/etcd_grove/examples/goose/prophkv/GetAny.lean`):

```lean
/-- The prophecy says that `GetAny` returns the first read's answer. -/
def firstWins (pvs : List val) : Prop := pvs.head? = some (#true : val)

/-- The first read's outcome: the caller's update fired with its answer (the prophecy says it is
returned), or not, the update kept. -/
def firstRead (γ : GName) (k : GoString) (pvs : List val) (Q : GoString → IProp GF)
    (v1 : GoString) : IProp GF :=
  iprop((⌜firstWins pvs⌝ ∗ Q v1) ∨
    (⌜¬ firstWins pvs⌝ ∗ AU <{ ∃∃ (m : GMap GoString GoString), kvState γ m }> @ ⊤, ∅
      <{ kvState γ m, COMM Q ((m !! k).getD go!"") }>))
```

`firstRead` is the postcondition the proof passes to the first `Get`: by
cases on the prophecy, the AU fired there, or it is carried to the second
`Get`. After `ResolveBool`, `pvs = #(r%2==0) :: _` contradicts the wrong
branch.

## Rocq (vMVCC): the prophecy in the global invariant

Paper: Chang et al., "Verifying vMVCC, a high-performance transaction library
using multi-version concurrency control", OSDI 2023,
<https://pdos.csail.mit.edu/papers/vmvcc:osdi23.pdf>. Code:
<https://github.com/mit-pdos/vmvcc>; proofs in Perennial,
`src/program_proof/mvcc/` (tag `sosp2023`).

`src/program_proof/mvcc/proph_proof.v` L53-54, L71-76:
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/mvcc/proph_proof.v#L71-L76>

```coq
Definition mvcc_proph (γ : mvcc_names) (p : proph_id) (acs : list action) : iProp Σ :=
  ∃ (pvs : list val), ⌜decode_actions pvs = acs⌝ ∗ proph p pvs.
...
Lemma wp_ResolveRead γ p (tid key : u64) (ts : nat) :
  ⊢ {{{ ⌜int.nat tid = ts⌝ }}}
    <<< ∀∀ acs, mvcc_proph γ p acs >>>
      ResolveRead #p #tid #key @ ∅
    <<< ∃ acs', ⌜acs = ActRead ts key :: acs'⌝ ∗ mvcc_proph γ p acs' >>>
    {{{ RET #(); True }}}.
```

`src/program_proof/mvcc/mvcc_inv.v` L87-107:
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/mvcc/mvcc_inv.v#L87-L107>

```coq
Definition mvcc_inv_sst_def γ p : iProp Σ :=
  ∃ (tids_nca tids_fa : gset nat)
    (tmods_fci tmods_fcc tmods : gset (nat * dbmap))
    (ts : nat) (m : dbmap) (past future : list action),
    (* Prophecy. *)
    "Hproph" ∷ mvcc_proph γ p future ∗
    (* Current timestamp. *)
    "Hts"    ∷ ts_auth γ ts ∗
    (* Global database map, i.e., auth element of the global ptsto. *)
    "Hm"     ∷ dbmap_auth γ m ∗
    (* Per-key invariants. *)
    "Hkeys"  ∷ ([∗ set] key ∈ keys_all, per_key_inv_def γ key tmods ts m past) ∗
    (* Ok txns. *)
    "Hcmt"   ∷ cmt_inv_def γ tmods future ts ∗
    (* Doomed txns. *)
    "Hnca"   ∷ nca_inv_def γ tids_nca future ts ∗
    "Hfa"    ∷ fa_inv_def  γ tids_fa future ts ∗
    "Hfci"   ∷ fci_inv_def γ tmods_fci past future ts ∗
    "Hfcc"   ∷ fcc_inv_def γ tmods_fcc future ts ∗
    (* TIDs are unique among FC sets. *)
    "%Hfcnd" ∷ ⌜fc_tids_unique tmods_fci tmods_fcc tmods⌝.
```

One prophecy for the whole library predicts the sequence of reads, commits
and aborts (`future`); the invariant classifies every transaction by what the
future says it will do (will commit: `cmt_inv`; doomed: `nca`, `fa`, ...), so a
read can be linearized at the transaction's timestamp as soon as it happens.

## Rocq (Iris)

Paper: Jung et al., "The Future is Ours: Prophecy Variables in Separation
Logic", POPL 2020, <https://plv.mpi-sws.org/prophecies/>. Examples (RDCSS,
conditional increment, Herlihy–Wing queue) in iris-examples
`theories/logatom/`; see `helping.md` for RDCSS's invariant.
