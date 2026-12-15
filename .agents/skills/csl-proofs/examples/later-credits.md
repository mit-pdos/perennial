# Later credits: stripping laters without a program step

**Implementation aspect.** At a linearization point the proof must use
something that is only available under a later (`▷`): an atomic update stored
in an invariant, a saved predicate, a non-timeless invariant's content, a
message predicate that mentions other invariants. One Go step (a CAS, a
channel commit) may need several such openings, or the opening happens inside
another thread's step (helping), where there is no step of one's own to pay
with.

**Technique.** Each program step can hand out a later credit `£ 1`; a credit
spent in a fancy update removes one later: `lc_fupd_elim_later : £ 1 -∗ ▷ P
-∗ |={E}=> P`. Collect credits from the pure steps before the critical one
(`wp_auto_lc n`) and pass them along: specs that need them say so (`£ 1 ∗ …
-∗ sendAu …`); helpers that fire stored AUs carry their own; a crash law that
reopens an invariant asks for its credits too.

## Lean (iris-lean): the rule

`Iris/Iris/BI/LaterCredits.lean` (iris-lean at `40e6418437a794dcd0429bfbe4d6b60fdafb2ecd`) L47-50:

```lean
@[rocq_alias BiFUpdLaterCredits]
class BIFUpdLaterCredits (PROP : Type _) [BI PROP] [BILaterCredits PROP] [BIFUpdate PROP] where
  lc_fupd_elim_later {E : CoPset} {P : PROP} : £ 1 -∗ (▷ P) -∗ |={E}=> P
export BIFUpdLaterCredits (lc_fupd_elim_later)
```

## Lean (Perennial): getting and spending credits

`docs/PERENNIAL_PROOF_REFERENCE.md`, §5 "Later credits":

> `wp_auto_lc n` (or `wp_apply (lc := n) ...`, `wp_pure_lc H`, `wp_call_lc H`) yields
> `£ 1` hypotheses. Use them to strip a later from a non-timeless hypothesis under
> a fancy update: `imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc1 Hi with Hi`
> (`once.lean`), or `inext 1 credit: Hlc1` (iris-lean).

A spec that hands credits to its caller's update,
`Perennial/Golang/Theory/Chan/AuSpec/ChanAuSend.lean` L831-834:

```lean
theorem wp_Send (ch : Loc) (v : V) (γ : ChanNames) :
    ⊢ ∀ Φ : val → IProp GF, isChan ch γ V -∗
      (£ 1 ∗ £ 1 ∗ £ 1 ∗ £ 1 -∗ sendAu γ v (Φ #())) -∗
      WP (App (Val (ch @!! go.GoType.PointerType (channel.Channel.ty t) @!! go!"Send")) (Val #v)) {{ Φ }} := by
```

The client's `sendAu` runs at up to two linearization points (offer and
commit) and may open invariants holding laters at each; the channel's
implementation provides four credits for that.

## Lean (etcd-grove): budgeting credits for a crash law

`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/robust/Facade.lean`
(etcd-grove `lean` `3bf9787267d`), above `MemberDiskI.crash.law`:

```lean
/-- **(F10, #92 2026-12-09) The crash law's later credits**: the adequacy's crash step gives one (`CrashBootWpGT`), and
theorem A''s proof deposits four more in the generation slot's booted arm at the `NewServer` step, from the deployment
literal's pure steps (`wp_deploymentLit_lc10`); the components' crash needs five (the data handles' three,
`dataBody_crash`; raft's durable invariant's one, `rnDurK_crash.law`; the member invariant's one). -/
abbrev crashCredits : Nat := 5
```

At a crash there is no program step to pay for reopening the crashed
generation's invariants, so the credits are collected earlier (from pure
steps of the boot) and deposited where the crash handler will find them.

## Rocq (iris-examples): a helper pays for the helpee's AU

`theories/logatom/rdcss/rdcss.v` L501 (see `helping.md`):

```coq
        iMod (lc_fupd_elim_later with "Hlc AU") as "AU".
```

Paper: Spies, Gäher, Tassarotti, Jung, Krebbers, Birkedal, Dreyer, "Later
Credits: Resourceful Reasoning for the Later Modality", ICFP 2022,
<https://plv.mpi-sws.org/later-credits/>. Iris's rule:
`iris/bi/later_credits.v` L49
(<https://github.com/rocq-iris/iris/blob/9ef17a3ab02d4a9492915bdb11119b8b3bf2b80e/iris/bi/later_credits.v#L43-L56>).
