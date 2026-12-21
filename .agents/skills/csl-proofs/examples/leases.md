# Leases: time-bounded promises over a real-time clock

**Implementation aspect.** A leader serves reads (or a lessor keeps a key
alive) from local state while it holds a lease, a promise from others not to
act until a deadline; the deadline is computed from a local clock reading, and
clocks drift.

**Technique.** Two pieces of ghost state:
- **Real time** as a global monotone counter (`mono_nat`): an authority held by
  the clock's model, and persistent lower bounds handed out at each clock read
  (`is_time_lb`, `realTimeLb`). A clock read is a linearization point: the
  spec takes an (atomic) update run at the instant of the read.
- **The promise** as a monotone expiration (`mono_nat` lower bound, or a
  promise list's lower bound). The protected resource sits in an invariant
  that may only be emptied once real time has passed the expiration (`R ∨
  is_time_lb expiration ∗ token`). Holding "valid until `e`" and a clock reading
  `t < e` opens the resource.
Drift is a pure fact about readings (`1 + ρ` in the deadline), not ghost state.

## Rocq (Grove): the renewable lease

`src/program_proof/simplepb/renewable_lease.v` L22-48 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/simplepb/renewable_lease.v#L22-L48>

```coq
Definition is_lease_valid_lb γl (t:u64) :=
  mono_nat_lb_own γl (int.nat t)
.

Definition own_lease_expiration γl (t:u64) :=
  mono_nat_auth_own γl (1/2) (int.nat t)
.

Local Definition is_lease_inv N γl γtok R : iProp Σ :=
  inv N (∃ expirationTime, own_lease_expiration γl expirationTime ∗
         (R ∨ is_time_lb expirationTime ∗ ghost_var γtok 1 ()))
.
...
Lemma lease_acc N e R γl t {E} :
  ↑N ⊆ E →
  int.nat t < int.nat e →
  is_lease_valid_lb γl e -∗
  is_lease N γl R -∗
  own_time t ={E,E∖↑N}=∗
  ▷ R ∗ (▷ R ={E∖↑N,E}=∗ own_time t)
```

The clock (`src/goose_lang/ffi/grove_ffi.v` L350-351, L1297-1301):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/goose_lang/ffi/grove_ffi.v#L1297-L1301>

```coq
  Definition is_time_lb (t:u64) := @mono_nat_lb_own Σ (goose_groveGS.(groveG_timeG)) grove_time_name (int.nat t).
  Definition own_time (t:u64) := @mono_nat_auth_own Σ (goose_groveGS.(groveG_timeG)) grove_time_name 1 (int.nat t).
...
  Lemma wp_GetTimeRange :
    ⊢ ∀ (Φ:goose_lang.val → iProp Σ),
    (∀ (l h t:u64), ⌜int.nat t <= int.nat h⌝ -∗ ⌜int.nat l <= int.nat t⌝ -∗
                    own_time t -∗ |NC={⊤}=> (own_time t ∗ Φ (#l, #h)%V)) -∗
  WP GetTimeRange #() {{ Φ }}.
```

`lease_acc` is the key rule: while `t < e` the time-out branch is impossible
(it would need `is_time_lb e` against `own_time t`), so `R` is inside. The
expiration's other half stays with the lease holder, who can only raise it
(renewal). Clock uncertainty is the interval `[l, h]` around the true `t`.

## Lean (Perennial): real time and the clock read

`Perennial/GooseLang/Ext/Clock/Specs.lean` L211-218, L404 (`wp_clockNowAU`):

```lean
/-- The real time is `τ`: the authority over the counter. -/
def realTimeAuth (hG : ClockGlobalGS GF) (τ : Nat) : IProp GF :=
  letI := hG.allG
  monoNatAuthOwn hG.timeName 1 τ

/-- Real time has reached `τ` (persistent). -/
def realTimeLbG (hG : ClockGlobalGS GF) (τ : Nat) : IProp GF :=
  letI := hG.allG
  monoNatLbOwn hG.timeName τ
```

`wp_clockNowAU` runs the caller's update at the reading with `ownRealTime τ'`
lent, and returns `machineClockLb mono` (this machine's monotonic clock) and
`realTimeLb τ'`. `time.Now.spec` is in `Perennial/Spec/time/Now.lean`;
`Perennial/ProgramLogic/ClockTest.lean` exercises it.

## Lean (etcd-grove): lease promises in etcd's lessor

`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRequest.lean` L1521-1533,
`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean` L61-62,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/LeaseTimeInv.lean` L798-800,
`Spec/time/NowAtomic.lean` L41 (etcd-grove `lean` `3bf9787267d`):

```lean
def validUntilUnderK (γk : KVNames) (id c : w64) (X : Rat) : IProp GF :=
  iprop((∃ (γp : GName) (ps : List PEv), id ↪[γk.lp]□ γp ∗ monoListLbOwn γp ps ∗ ⌜(false, c, X) ∈ ps ∧ pevOk ps⌝) ∗
    promiseWitK γk id c)
...
def validUntilK (γk : KVNames) (id : w64) (X : Rat) : IProp GF :=
  iprop(∃ c : w64, validUntilUnderK γk id c X)
```

```lean
def promiseUntilK (τ0 : Rat) (t : w64) : Rat :=
  τ0 + ((sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho)
```

```lean
def leaseTimeInvK (γk : KVNames) (γs : ServerRaftNames) : IProp GF :=
  iprop(inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk γs) ∗
    (⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieX γk))
```

```lean
abbrev time.Now.atomicSpec : Prop :=
  ∀ (r : w64) (Q : Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.Now)) (Val #()))
  {{ (t : time.Time), RET #t;
      ∃ (mono s : w64) (τ' : Nat), Q τ' mono ∗ machineClockLb mono ∗
```

- A lease's promises are a per-lease mono list (named in the ghost map
  `γk.lp`); `validUntilK id X` is a lower bound containing the promise "valid
  until real time `X`", and `promiseWitK` ties it to a committed prefix of the
  raft log in which the lease is live.
- `promiseUntilK τ0 t` is the deadline the lessor may promise for TTL `t`
  seconds given a request sent at real time `τ0`, discounted by the drift
  bound `ρ`.
- The revoke right is an exclusive per-lease token (`revokeTokK`, L1541);
  the clients' expiry fact is `realTimeLbK γk X`, real time has reached `X`
  (L1553).
- `time.Now.atomicSpec` exposes the clock read's linearization point to the
  lease code (`readAU r Q`), so the proof records the real time of the read.
