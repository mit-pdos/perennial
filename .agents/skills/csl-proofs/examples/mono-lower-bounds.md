# Monotone ghost state: lower bounds that never go stale

**Implementation aspect.** A log, epoch, term or counter only grows, and a
thread that read it once (or a message that quoted it) relies on what it saw
after the lock is released or the message has travelled.

**Technique.** Keep the authority (`monoListAuthOwn γ 1 l`, `monoNatAuthOwn`)
with the real value; hand out persistent lower bounds (`monoListLbOwn γ l'`,
`monoNatLbOwn`). Validity gives `l' <+: l` (prefix) or `n' ≤ n`; growing the
authority mints a new bound. A bound is a fact that no later step can falsify,
so it can be copied into messages and other nodes' invariants.

## Lean (Perennial): `Perennial/Ghost/MonoList.lean`, `MonoNat.lean`

`MonoList.lean` L48-55, L107-108, L175-177:

```lean
def monoListAuthOwn (γ : GName) (q : Qp) (l : List A) : IProp GF :=
  own γ (MonoList.auth (DFrac.own q) (l.map encodeO))

def monoListLbOwn (γ : GName) (l : List A) : IProp GF :=
  own γ (MonoList.lb (l.map encodeO))

def monoListIdxOwn (γ : GName) (i : Nat) (a : A) : IProp GF :=
  iprop(∃ l : List A, ⌜l[i]? = some a⌝ ∗ monoListLbOwn γ l)
...
theorem mono_list_auth_lb_valid (γ : GName) (q : Qp) (l1 l2 : List A) :
    ⊢ monoListAuthOwn (GF := GF) γ q l1 -∗ monoListLbOwn γ l2 -∗ ⌜q ≤ 1 ∧ l2 <+: l1⌝ := by
...
theorem monoListAuthOwn_update {γ : GName} {l : List A} (l' : List A) (h : l <+: l') :
    ⊢ monoListAuthOwn (GF := GF) γ 1 l ==∗
      monoListAuthOwn γ 1 l' ∗ monoListLbOwn γ l' := by
```

`MonoNat.lean`: `monoNatAuthOwn`, `monoNatLbOwn`, `mono_nat_own_update`,
`monoNatLbOwn_valid`. iris-lean: `Iris/Iris/BI/Lib/MonoList.lean`
(`Iris.MonoList.auth_own`, `lb_own`), `Iris/Iris/BI/Lib/MonoNat.lean`.

## Rocq (Grove, primary/backup): epochs and accepted logs

`src/program_proof/simplepb/pb_protocol.v` L51-54, L66-71 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/simplepb/pb_protocol.v#L51-L71>

```coq
Definition own_epoch γ (epoch:u64) : iProp Σ :=
  mono_nat_auth_own γ.(pb_epoch_gn) 1 (int.nat epoch).
Definition is_epoch_lb γ (epoch:u64) : iProp Σ :=
  mono_nat_lb_own γ.(pb_epoch_gn) (int.nat epoch).
...
Definition own_accepted γ epoch σ : iProp Σ :=
  epoch ⤳l[γ.(pb_accepted_gn)] σ.
Definition is_accepted_lb γ epoch σ : iProp Σ :=
  epoch ⤳l[γ.(pb_accepted_gn)]⪰ σ.
Definition is_accepted_ro γ epoch σ : iProp Σ :=
  epoch ⤳l[γ.(pb_accepted_gn)]□ σ.
```

Per epoch, a map of mono lists (`src/program_proof/simplepb/fmlist_map.v`): the replica owns
`own_accepted`, a primary that got an ack holds `is_accepted_lb`, and
`is_accepted_ro` is the frozen (read-only, persistent) form. The
commit argument (`committed_by`, in `dist-protocol-ghost.md`) is a conjunction
of such lower bounds.

## Lean (etcd-grove): raft's committed-log lower bound

`Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvRaftLog.lean` L402-403 (etcd-grove `lean` `3bf9787267d`):

```lean
def srvRLogLb (γ : ServerRaftNames) (L : List EntryModel) : IProp GF :=
  iprop(isCommittedLogLb γ.raft.cl (srvLE γ L) ∗ ⌜srvIdxOkW γ.ai0 L⌝)
```

`isCommittedLogLb` (`Proof/go_etcd_io/raft/v3/InvNode.lean` L106, sealed) is a
mono-list lower bound on the cluster's committed log; the server's apply loop
holds one for every entry it has applied, so "this entry is committed" survives
leader changes. The lease promises of `leases.md` are the same pattern on a
per-lease `monoListLbOwn` (`validUntilUnderK`).

## Rocq (Iris)

`iris/base_logic/lib/mono_list.v` L162-164 (Iris mirror `9ef17a3`):
<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris/base_logic/lib/mono_list.v#L162-L164>

```coq
  Lemma mono_list_auth_own_update {γ l} l' :
    l `prefix_of` l' →
    γ ↪●ML l ==∗ γ ↪●ML l' ∗ γ ↪◯ML l'.
```
