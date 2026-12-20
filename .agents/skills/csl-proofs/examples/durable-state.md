# Durable state and crash invariants

**Implementation aspect.** The program writes through a cache (page cache,
disk write-back, DMA) and syncs some of it; a crash keeps only the disk, and
possibly a torn write (one sector of a block, a size between the old and new
one), a prefix of the synced log, or an unsynced tail. The restart code reads
whatever is there and must rebuild a consistent state.

**Technique.** State what survives in the logic, independently of how the WP
is set up:
1. **Split durable from volatile.** The durable state's ghost authority lives
   in a layer that survives the crash (a fixed/global ghost name, a
   crash-spanning invariant); everything per-run is allocated fresh at each
   boot ("generation") and simply abandoned at a crash.
2. **State the durable invariant over the disk as it is,** not over the
   program's intent: what a crash could leave (each byte's crash candidates, a
   size range, a torn sector) is in the invariant.
3. **A pure recovery function.** Say what a reboot would find as a function of
   the physical disk (`fsRecovery P D`); the invariant keeps "recovering the
   current disk gives the last committed state", so recovery is "logically
   invisible": the restart code re-establishes the running invariant from the
   same fact.
4. **Monotone history with "synced/durable up to" lower bounds**: the committed
   history is a mono list; a durability receipt is a lower bound on it, which
   survives the crash because its authority is in the durable layer.
5. **Generations.** A crash-spanning invariant has the shape `P ∨ crashed ∗
   tok`: while running, `P`; once the generation crashed, its contents can be
   taken (once, with `tok`) by the next generation's boot.

**Caution.** xv6iris is research code; its patterns may need tightening. The
fragments below were checked to be used by sorry-free proofs at the commit
given.

## Lean (xv6iris): the machine's durable disk and the crash invariant

xv6iris (`mit-pdos/xv6iris`, branch `lean`, commit `5cb9df992c45829f6210b3e4176962d7b7a4c408`);
paper: <https://arxiv.org/abs/2609.04043>; design notes `claude-notes/design/crash.md`.

`MachCSL/Resources.lean` L1076-1078, L1091, L1585-1592:

```lean
def diskFixedAuth (dk : Nat → BitVec 8) : IProp GF :=
  diskImgAuthSized (MachFixedGS.diskName (hlc := hlc) (GF := GF))
    (MachFixedGS.diskSize (hlc := hlc) (GF := GF)) dk
...
def diskFixedInterp (g : GState) : IProp GF := diskFixedAuth (diskOf g.m.devs)
...
def crashN : Namespace := ndot nroot "crash"

/-- THE CRASH INVARIANT (Rocq `crash_inv`): the client's predicate, and
nothing beside it -- the tie to the real disk is the auth/fragment agreement
against `diskFixedInterp`, available to the one opener (the disk's drain) at
its step.  Allocated once, in adequacy, over the fixed layer's `crashPred`;
it spans power cycles for free, since neither power arm moves the image. -/
def crashInv : IProp GF := inv crashN (MachFixedGS.crashPred (hlc := hlc) (GF := GF))
```

The machine's state interpretation always holds `● disk` under one fixed ghost
name (`diskFixedInterp`, a conjunct outside the per-era state in
`powerInterp`, L1098-1103); the client's `crashPred`, in one invariant, owns
the fragments. Rule of the design: no thread that can die owns a durable
resource. A generation counter (`genAuth`, a mono nat; `genDead gen` is its
lower bound `gen + 1`, L1028) lets old threads be abandoned, never revoked.

## Lean (xv6iris): the file system's crash predicate

`Xv6/FsCrashPure.lean` L157-162, `Xv6/FsCrashRec.lean` L78-89,
`Xv6/FsCrash.lean` L66-70, `Xv6/FsCrashArm.lean` L99-100:

```lean
/-- THE RECOVERY RELATION: `D` is what a reboot would find, read off the
physical disk `P` alone (Rocq `fs_recovery`). -/
def fsRecovery (P : Nat → List (BitVec 8)) (D : BlockMap) (cov : ExtTreeSet Nat compare)
    (logstart : Nat) : Prop :=
  D = fsInstall P logstart (hdrDec (P (logHdrBno logstart))).2
    (fsRestrict P (fsHomeList cov logstart))
```

```lean
structure FsRec where
  frD : BlockMap
  frHist : List BlockMap
...
def fsRecWf (r : FsRec) (P : Nat → List (BitVec 8)) (cov : ExtTreeSet Nat compare)
    (logstart : Nat) : Prop :=
  fsRecovery P r.frD cov logstart ∧ r.frHist.getLast? = some r.frD ∧ hdrWf P cov logstart
```

```lean
def pFsAt (gt : GName) (γs : FsCrashNames) (cov : ExtTreeSet Nat compare) (logstart : Nat)
    (dk : Nat → BitVec 8) : IProp GF :=
  iprop(∃ r : FsRec,
    fsHistAuth γs.hist r.frHist ∗ ⌜fsRecWf r (fsBlocks dk) cov logstart⌝ ∗
    fsArm γs cov logstart dk ∗ pDurAt gt r.frD)
...
def fsReceipt (γs : FsCrashNames) (D : BlockMap) : IProp GF :=
  iprop(∃ l : List BlockMap, fsHistLb γs.hist (l ++ [D]))
```

Read: recovering the physical disk (log header decoded, logged blocks
installed over home blocks) gives the last committed map `frD`; the committed
history only grows (`fsHistAuth`); `fsReceipt D` (a lower bound) is the
durability receipt a `sync` returns. A dirty-log boot is the steady state after
commit and before install, so `install_trans` at boot reuses the same permits.
(`fsArm` ties the current era's in-memory mirror to the disk; it needs the
header essay of `Xv6/FsCrashArm.lean` and is not shown.)

How a torn write enters the invariant: see `escrow.md` (`diskWritePermit`,
one permit per 512-byte sector, in any order).

## Lean (etcd-grove): the file extension's crash model and the WAL invariant

Byte-level crash candidates, `GooseLang/Ext/Fs/Ghost.lean` L53-71 (etcd-grove `lean` `3bf9787267d`):

```lean
/-- What the ghost state holds of a byte of the page cache: its value and its crash candidates. -/
abbrev ByteG := w8 × Cands

/-- A durable byte holding `x`: its one candidate is `x`, as of the last sync. -/
abbrev durB (x : w8) : ByteG := (x, [(x, 0)])

/-- What the ghost state knows of a file. -/
structure OsMeta where
  /-- The size of the page cache. -/
  size : Nat
  /-- Bounds of the size a crash may leave the file with. -/
  lo : Nat
  hi : Nat
  /-- The mappings of the file: base address to length. -/
  maps : GMap Loc Nat
  /-- Every byte below the size outside `[dlo, dhi)` is durable (`durB`): a successful sync makes
  every byte so, and a change adds the bytes it announces. -/
  dlo : Nat
  dhi : Nat
```

The WAL's durable relation, `Proof/go_etcd_io/etcd/server/v3/storage/wal/Abs.lean`
L917 (`WalAbsD`; its fields `intact`, L938-940, and `synced`, L949) and `Inv.lean` L3693-3695:

```lean
  /-- Every named segment but the last holds exactly its frames, durable. -/
  intact : ∀ k (g : SegG), k + 1 < lay.segs.length → lay.segs[k]? = some g →
    g.bs = (segStream C Mr d lay.cuts (lay.first + k)).map durB
...
  /-- The synced operations' frames, in the last segment, are synced. -/
  synced : d.m ≤ d.H.length ∧
```

```lean
def walInv (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) : IProp GF :=
  iprop(⌜W.roots = R⌝ ∗ inv walN iprop((∃ s : AbsDiskState, walInvBody (L := L) (W := W) C Mr R jr r s) ∨
    (crashed (hC := L.goose_crashGS) ∗ walCrashTok (W := W))))
```

- The abstract WAL (`WalDur`, `GooseLang/Ext/AbsDisk/Impl.lean` L148) is a
  history `H` with `m` the synced prefix; `WalAbsD` relates it to the bytes of
  the segment files: every segment but the last is all `durB` (durable), the
  last is durable below its synced offset, and its size after a crash lies in
  `[lo, hi]`.
- Torn tails: `TornHandle` (`wal/Inv.lean` L1089) says the last segment read
  below its least crash size `lo` ends in a torn record the decoder stops at;
  `TgtPre` (`wal/Abs.lean` L432) bounds what that tail may decode to by the
  pre-crash history.
- "Synced up to" lower bound per incarnation: `walSyncedLb dir i n`
  (`wal/Ghost.lean` L571).
- `walInv` is the generation pattern: contents, or the generation's
  persistent `crashed` with the WAL's exclusive crash token, so the next
  generation takes the contents once.
- Generation handover in the file extension: `crashRest`
  (`GooseLang/Ext/Fs/CrashTok.lean` L183) relates the old generation's ghost
  authorities to the new one's fresh names through `OsCrash st st'`, and the
  crash relation itself is `MachineCrash` (`GooseLang/Ext/Fs/Impl.lean` L1459).

## Lean (Perennial): the crash-spanning invariant shape

`Perennial/GooseLang/NotCrashed.lean` L120-121 and
`Perennial/ProgramLogic/NotCrashedChanTest.lean` L93-94:

```lean
theorem inv_nc_acc {N : Namespace} (Hsub : ↑N ⊆ E) :
    inv N iprop(P ∨ crashed ∗ Q) ⊢ |NC={E, E \ ↑N}=> ▷ P ∗ (▷ P ={E \ ↑N, E}=∗ True) := by
```

```lean
abbrev crashInv (γ γm γt : GName) (k : Nat) : IProp GF :=
  iprop((∃ m : Nat, ghostVar γ 1 (k + m) ∗ ghostVar γm (1 : Qp).half m) ∨ crashed ∗ token γt)
```

The global ghost state (`GooseGlobalGS`: invariants, prophecies, receipts) survives a crash;
the local one (`GooseLocalGS`: heap, thread tokens, crash token) is per generation
(`Perennial/GooseLang/CrashAdequacy.lean`, `goose_crash_adequacy`).
`docs/PERENNIAL_PROOF_REFERENCE.md`, "Crashes", explains the crash token.

## Rocq (GoJournal): durable lower bounds and the post-crash form

`src/program_proof/wal/invariant.v` L637-644, L671-672 (Perennial tag `sosp2023`):
<https://github.com/mit-pdos/perennial/blob/820a2a9ab088d298f9854961c55c010d6ea1858d/src/program_proof/wal/invariant.v#L637-L644>

```coq
Definition disk_inv γ s (cs: circΣ.t) (dinit: disk) : iProp Σ :=
  ∃ installed_txn_id installer_txn_id diskEnd_txn_id,
      "Hinstalled" ∷ is_installed γ s.(log_state.d) s.(log_state.txns) installed_txn_id installer_txn_id diskEnd_txn_id ∗
      "Hdurable"   ∷ is_durable γ cs s.(log_state.txns) installed_txn_id installer_txn_id diskEnd_txn_id ∗
      "#circ.start" ∷ is_installed_txn γ cs s.(log_state.txns) installed_txn_id s.(log_state.installed_lb) ∗
      "#circ.end"   ∷ is_durable_txn γ cs s.(log_state.txns) diskEnd_txn_id s.(log_state.durable_lb) ∗
...
Definition wal_post_crash σ: Prop :=
  S (σ.(log_state.durable_lb)) = length σ.(log_state.txns).
```

`disk_inv` is the durable half, over the on-disk circular log `cs`: which
transactions are installed in place and which are durable in the log, each
with a lower bound (`installed_lb`, `durable_lb`) in the abstract state. The
in-memory half is `is_wal_mem`; after a crash only `is_wal_inner_durable`
(L674) remains, whose abstract state satisfies `wal_post_crash`: everything
past the durable lower bound was lost.
