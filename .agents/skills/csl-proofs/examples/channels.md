# Ownership transfer through channels and queues

**Implementation aspect.** A goroutine sends a value on a Go channel and stops
touching what it refers to; the receiver now owns it. Unbuffered channels
rendezvous, buffered ones queue, `close` wakes every receiver, `select` with
`default` may not receive at all.

**Technique.** Specify the channel by a logically atomic spec over an abstract
channel state (`ownChan γ V s`, with states `Idle`, `SndPending v`,
`RcvPending`, `SndCommit v`, `Buffered vs`, `Closed vs`, ...), and build
idioms on top by an invariant that says what each state carries: in the
simplest one (a "bag"), every value in flight carries `P v`, so `send` gives
up `P v` and `receive` gets it. Protocols with replies (a request with a
result channel) nest a second channel's handle in `P`.

## Lean (Perennial): the atomic channel spec

`Perennial/Golang/Theory/Chan/AuSpec/ChanAuBase.lean` L240-253 and
`ChanAuSend.lean` L831-834:

```lean
/-- Slow path send: may need to block and wait. -/
def sendAu (v : V) (Φ : IProp GF) : IProp GF :=
  iprop(|NC={⊤,∅}=> ▷ ∃ s : ChanState V, "Hoc" ∷ ownChan γ V s ∗
    "Hcont" ∷
    (match s with
      -- Case: Receiver is waiting, can complete immediately
      | .RcvPending => iprop(ownChan γ V (.SndCommit v) ={∅,⊤}=∗ Φ)
      -- Case: Channel is idle, need to wait for receiver
      | .Idle => iprop(ownChan γ V (.SndPending v) ={∅,⊤}=∗ sendNestedAu (V := V) γ Φ)
      -- Case: Channel is closed, client must rule this out
      | .Closed _ => iprop(False)
      ...
      | .Buffered buff => iprop(ownChan γ V (.Buffered (buff ++ [v])) ={∅,⊤}=∗ Φ)
      | _ => iprop(True)))
```

```lean
theorem wp_Send (ch : Loc) (v : V) (γ : ChanNames) :
    ⊢ ∀ Φ : val → IProp GF, isChan ch γ V -∗
      (£ 1 ∗ £ 1 ∗ £ 1 ∗ £ 1 -∗ sendAu γ v (Φ #())) -∗
      WP (App (Val (ch @!! go.GoType.PointerType (channel.Channel.ty t) @!! go!"Send")) (Val #v)) {{ Φ }} := by
```

An unbuffered send has two linearization points: offering (`Idle` →
`SndPending v`) and, later, the commit when a receiver arrives
(`sendNestedAu`). The four later credits pay for opening the client's
invariants at those points (`later-credits.md`).

## Lean (Perennial): the bag idiom

`Perennial/Golang/Theory/Chan/Idioms/Bag.lean` L32-43, L132-135, L206-209:

```lean
/-- The bag invariant. -/
def chanBagInv (γ : ChanNames) (P : V → IProp GF) : IProp GF :=
  iprop(∃ (s : ChanState V), "Hch" ∷ ownChan γ V s ∗
    (match s with
     | .Idle => iprop(True)
     | .SndPending v => P v
     | .SndCommit v => P v
     | .Buffered vs => iprop([∗list] v ∈ vs, P v)
     | .Closed _ => iprop(False)
     | _ => iprop(True)))

def isChanBagDef (γ : ChanNames) (ch : Loc) (P : V → IProp GF) : IProp GF :=
  iprop("#Hch" ∷ isChan ch γ V ∗ "#Hinv" ∷ inv nroot (chanBagInv γ P))
...
theorem wp_bag_receive (γ : ChanNames) (ch : Loc) (P : V → IProp GF) :
    {{ isChanBag γ ch P }}
      (App (Val (chan.receive t)) (Val #ch))
    {{ (v : V), RET (PairV #v #true); P v }} := by
...
theorem wp_bag_send (γ : ChanNames) (ch : Loc) (v : V) (P : V → IProp GF) :
    {{ isChanBag γ ch P ∗ P v }}
      (App (App (Val (chan.send t)) (Val #ch)) (Val #v))
    {{ RET #(); True }} := by
```

Other idioms in the same directory: `Spsc`, `SyncSpsc`, `Mpmc`, `Handshake`,
`Future`, `Broadcast`, `Lock` (a lock built on a channel), `Contrib`.

## Lean (etcd-grove): a request with its reply channel

`Proof/go_etcd_io/raft/v3/InvNodeChan.lean` L589-595 (etcd-grove `lean` `3bf9787267d`):

```lean
@[no_expose] def propP (γ : NodeNames) (pm : msgWithResult) : IProp GF :=
  iprop((∃ (d : List w8) (γr : HandoffNames),
    msgInC γ.raft.maxData.isSome pm.m' (DFrac.own 1) ⟨propMsgM, [propEntryM d], none, [], []⟩ ∗
    propData γ.raft (propEntryM d) ∗ entTk γ.raft (propEntryM d) ∗
    isHandoff γr pm.result' stepErr iprop(True) iprop(True) ∗
    handoffProducer γr false) ∨
    (⌜pm.result' = zero_val GoChan⌝ ∗ fwdP γ pm.m'))
```

What a proposal on raft node's `propc` carries: the owned message, the right
to propose its data, and a one-shot reply channel (`isHandoff`, from
`Proof/go_etcd_io/etcd/cache/v3/Handoff.lean` L67-84) with the producer's
side, so the raft goroutine can answer exactly once.

## Rocq (Actris): session-typed channel protocols

When a channel carries a *sequence* of messages with different meanings,
Actris gives each endpoint a dependent separation protocol: `<!> MSG v {{ P }};
p` (send `v` with `P`, continue as `p`) and its dual `<?>`. Upstream:
`gitlab.mpi-sws.org/iris/actris` (unreachable when this was written); quoted from the GitHub mirror at
commit `858f21a9e6c10e5a44052ebd083f18ccd54f053f`,
`theories/channel/channel.v` L238-241, L314-317
(<https://github.com/sertel/actris/blob/858f21a9e6c10e5a44052ebd083f18ccd54f053f/theories/channel/channel.v#L238-L317>;
current Actris has this file at `actris/channel/channel.v`):

```coq
  Lemma send_spec c v p :
    {{{ c ↣ <!> MSG v; p }}}
      send c v
    {{{ RET #(); c ↣ p }}}.
...
  Lemma recv_spec {TT} c (v : TT → val) (P : TT → iProp Σ) (p : TT → iProto Σ) :
    {{{ c ↣ <?.. x> MSG v x {{ ▷ P x }}; p x }}}
      recv c
    {{{ x, RET v x; c ↣ p x ∗ P x }}}.
```

Papers: Hinrichsen, Bengtson, Krebbers, "Actris: Session-Type Based Reasoning
in Separation Logic", POPL 2020,
<https://popl20.sigplan.org/details/POPL-2020-Research-Papers/35/Actris-Session-Type-Based-Reasoning-in-Separation-Logic>;
"Actris 2.0", LMCS 2022, <https://lmcs.episciences.org/6869/pdf>.
