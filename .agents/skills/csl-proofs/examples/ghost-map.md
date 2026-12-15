# Authoritative ghost map (auth/frag)

**Implementation aspect.** A table (a reply cache, a per-key store, a set of
open requests) lives behind a lock or in an invariant, but threads need to own
or remember single entries without holding the whole table.

**Technique.** Keep `ghostMapAuth γ 1 m` (the whole map) in the invariant next
to the physical table, and hand out `k ↪[γ] v` (an entry, owned or `□`
persistent) to threads. `ghost_map_lookup` ties an entry to the table;
`ghost_map_update` needs both and changes both.

## Lean (Perennial): `Perennial/Ghost/GhostMap.lean`

Lines 157-173:

```lean
/-- Authoritative ownership (fraction `q`) of the whole map `m`. -/
def ghostMapAuth (γ : GName) (q : Qp) (m : GMap K V) : IProp GF :=
  own γ (HeapView.Auth (H := GMap Pos) (DFrac.own q) (encMap m))

/-- Ownership of the entry `k ↦ v`, with discardable fraction `dq`. -/
def ghostMapElem (γ : GName) (k : K) (dq : DFrac) (v : V) : IProp GF :=
  own γ (HeapView.Frag (H := GMap Pos) (Pos.Countable.encode k) dq (encV v))
...
/-- `k ↪[γ]□ v`: persistent read-only ownership. -/
notation:50 k:51 " ↪[" γ "]□ " v:51 => ghostMapElem γ k DFrac.discard v
/-- `k ↪[γ] v`: full ownership. -/
notation:50 k:51 " ↪[" γ "] " v:51 => ghostMapElem γ k (DFrac.own 1) v
```

Line 413:

```lean
theorem ghost_map_update {γ : GName} {m : GMap K V} {k : K} {v : V} (w : V) :
    ⊢ (ghostMapAuth γ 1 m : IProp GF) -∗ k ↪[γ] v ==∗
      ghostMapAuth γ 1 (m.insert k w) ∗ k ↪[γ] w := by
```

Also: `ghost_map_lookup`, `ghost_map_insert`, `ghost_map_insert_persist`,
`ghost_map_delete`, `ghostMapElem_persist`, and the `_big` variants.
iris-lean has the same construction as `ghost_map_auth`/`ghost_map_elem`
(`Iris/Iris/Instances/Lib/GhostMap.lean`, notation `γ ↪●MAP m`, `γ ↪◯MAP[k] v`).
A set version: `Perennial/Ghost/AuthSet.lean` (`authSetAuth`, `authSetFrag`).

## Rocq (Grove): the exactly-once RPC reply cache

`src/program_proof/grove_shared/erpc_lib.v` L92-106, Perennial tag `sosp2023`:
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/grove_shared/erpc_lib.v#L92-L106>

```coq
      "Hreply" ∷ (req.(Req_CID), req.(Req_Seq)) ↪[γrpc.(rc)] None ∗
...
        (∃ (last_reply:R), (req.(Req_CID), req.(Req_Seq)) ↪[γrpc.(rc)]□ Some last_reply ∗
```

The server's reply-cache map is `ghost_map_auth γrpc.(rc)`; each request's
invariant holds its entry, first owned and `None`, then frozen (`□`) at
`Some last_reply` once the server has run the request. Freezing is the step
that makes the reply stable for any retry. (Full invariant: `escrow.md`.)

## Lean (etcd-grove): ghost maps of raft's per-term logs

`Proof/go_etcd_io/raft/v3/Protocol/GhostState.lean` (etcd-grove `lean` at
`3bf9787267d`), `leadLogOwn` (L600-606):

```lean
  | .leader =>
      iprop(∃ γt, ∃ (M : GMap w64 (EntryM × w64)), ∃ l0,
        ⌜terms !! s.term = some ((γt, s.base), l0)⌝ ∗
        ghostMapAuth γt 1 M ∗
        ([∗map] i ↦ e ∈ M, i ↪[γt]□ e) ∗
```

A leader owns the authority of its term's index→entry map, and every entry it
has written is also handed out frozen (`□`): followers and the commit argument
quote `i ↪[γt]□ e` as a permanent fact about term `t`'s log.

## Rocq (Iris): the library

`iris/base_logic/lib/ghost_map.v` (GitHub mirror of Iris, commit `9ef17a3`),
L27-43 and L303-304:
<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris/base_logic/lib/ghost_map.v#L27-L43>

```coq
  Local Definition ghost_map_auth_def
      (γ : gname) (dq : dfrac) (m : gmap K V) : iProp Σ :=
    own γ (gmap_view_auth (V:=agreeR $ leibnizO V) dq (to_agree <$> m)).
...
  Lemma ghost_map_update {γ m k v} w :
    γ ↪●MAP m -∗ γ ↪◯MAP[k] v ==∗ γ ↪●MAP <[k:=w]> m ∗ γ ↪◯MAP[k] w.
```
