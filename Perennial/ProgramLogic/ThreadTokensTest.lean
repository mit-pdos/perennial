/-
Thread tokens: laws and examples (regression test).

The example is a counter of live goroutines in miniature: a 32-bit counter,
incremented with `atomic.AddUint32` by a thread that deposits its thread token
in the counter's invariant, so that the counter is matched by as many thread
tokens. Since `threadBound GF = T` tokens are contradictory, the counter stays
below `T`; under the premise `T ≤ 2^31` on the (otherwise unspecified) bound,
the 32-bit addition never wraps around, without any precondition on the
callers. This is the shape of the argument that a `sync.WaitGroup`'s counter,
backed by one token per goroutine that has been `Add`ed and not yet `Done`,
stays below `2^31` because that many goroutines cannot be live at once. A client
discharges the premise when it instantiates `T` in `goose_adequacy`.
-/
module

public import Perennial.Proof.sync.atomic
public import Perennial.GooseLang.Adequacy
public import Perennial.ProgramLogic.Bounds

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

namespace ThreadTokensTest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## The laws -/

section laws
variable {GF : BundledGFunctors} [AllG GF] [ThreadGS GF]

example (m n : Nat) : threadToks (m + n) ⊣⊢@{IProp GF} threadToks m ∗ threadToks n :=
  threadToks_add m n
example : ⊢@{IProp GF} threadToks 0 := threadToks_zero
example (n : Nat) : threadToks n ⊢@{IProp GF} ⌜n < threadBound GF⌝ := threadToks_lt n
example : threadToks (threadBound GF) ⊢@{IProp GF} False := threadBound_elim
example (n : Nat) : Timeless (threadToks n : IProp GF) := inferInstance
example : 1 < threadBound GF := threadBound_gt

-- levels: each of the `T` levels has its own `T - 1` tokens
example (l n : Nat) : levelToks l n ⊢@{IProp GF} ⌜n < threadBound GF⌝ := levelToks_lt l n
example (l m n : Nat) : levelToks l (m + n) ⊣⊢@{IProp GF} levelToks l m ∗ levelToks l n :=
  levelToks_add l m n
example : threadTok ⊣⊢@{IProp GF} levelTok 0 ∗ threadTokFrom 1 := threadTok_level0
example (l : Nat) (h : l < threadBound GF) :
    threadTokFrom l ⊣⊢@{IProp GF} levelTok l ∗ threadTokFrom (l + 1) := threadTokFrom_succ l h
example (l : Nat) (h : threadBound GF ≤ l) : threadTokFrom l ⊣⊢@{IProp GF} emp :=
  threadToksFrom_of_le l 1 h
example : threadTok ⊣⊢@{IProp GF} [∗list] l ∈ List.range (threadBound GF), levelTok l :=
  threadTok_bigSepL
-- whole tokens, however assembled from levels, are bounded by their level-0 tokens
example (n : Nat) : threadToks n ⊢@{IProp GF} levelToks 0 n ∗ threadToksFrom 1 n :=
  (threadToksFrom_succ 0 n (by have := threadBound_gt (GF := GF); omega)).1
-- no over-count: whole tokens held anywhere (`n`), the thread fuel (`t`) and level-0 tokens
-- parked anywhere (e.g. in `sync.tokJoinL` slots, `m`) are together fewer than `T`, so a thread
-- that splits its token and trades levels cannot make `Fork` exceed the bound
example (n t m : Nat) :
    threadToks n ∗ threadFuel t ∗ levelToks 0 m ⊢@{IProp GF} ⌜n + t + m < threadBound GF⌝ := by
  iintro ⟨Hn, Ht, Hm⟩
  unfold threadFuel
  ihave Hnt := (threadToks_add n t).2 $$ [Hn Ht]
  · iframe
  rw [threadToks_eq_from]
  icases (threadToksFrom_succ 0 (n + t) (by have := threadBound_gt (GF := GF); omega)).1 $$ Hnt
    with ⟨H0, -⟩
  ihave H := (levelToks_add 0 (n + t) m).2 $$ [H0 Hm]
  · iframe
  iapply levelToks_lt $$ H

end laws

/-! ## A counter of live threads that cannot overflow -/

section counter
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : sync.atomic.Assumptions]

def counterN : Namespace := nroot.@"threads"

/-- The counter invariant: the 32-bit counter `l` holds `n`, and `n` thread
tokens back it (one per registered thread). -/
def counterInv (l : Loc) : IProp GF :=
  iprop(∃ n : Nat, l ↦ (W32 n : w32) ∗ threadToks n)

theorem counter_alloc (l : Loc) :
    l ↦ (W32 0 : w32) ⊢@{IProp GF} |={⊤}=> inv counterN (counterInv l) := by
  iintro Hl
  iapply inv_alloc counterN ⊤ (counterInv l)
  inext
  unfold counterInv
  iexists 0
  iframe
  exact threadToks_zero

/-- Registering a thread (`atomic.AddUint32(l, 1)`) deposits the thread's token
and returns `n + 1` for some `n + 1 < 2^31`: the counter never reaches `2^31`,
provided the thread bound is at most `2^31`. -/
theorem wp_counter_register (Hbound : threadBound GF ≤ 2 ^ 31) (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ inv counterN (counterInv l) ∗ threadTok }}
      (App (App (Val (@! sync.atomic.AddUint32)) (Val #l)) (Val #(W32 1)))
    {{ (n : Nat), RET #(W32 (n + 1)); ⌜n + 1 < 2 ^ 31⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, Htok⟩ HΦ
  iapply sync.atomic.wp_AddUint32 l (W32 1) $$ %_ Hpkg
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold counterInv
  icases Hi with ⟨%n, Hl, Hn⟩
  -- the thread's token and the `n` tokens of the invariant bound `n + 1`
  icases threadToks_add_one_lt n $$ [Htok Hn] with ⟨%Hlt, Hn⟩
  · iframe
  iexists (W32 n)
  iframe Hl
  iintro Hl
  imod Hmask with -
  imod Hclose $$ [Hl Hn] with -
  · inext
    iexists n + 1
    rw [show W32 n + W32 1 = W32 ((n + 1 : Nat) : Int) by word]
    iframe
  imodintro
  rw [show W32 n + W32 1 = W32 ((n : Int) + 1) by word]
  iapply HΦ $$ %n
  ipureintro; omega

/-- A thread holding its token forks: it receives the new thread's token too
(here it keeps both), and the forked thread must end with a token (here it is
given one by its own proof, e.g. out of an invariant). Two tokens are then at
hand, so `2 < threadBound GF`. -/
example (e : Expr) (s : Stuckness) (E : CoPset) :
    threadTok ∗ ▷ WP e @ s; ⊤ {{ v, ⌜v.isPanic = false⌝ ∗ (threadTok : IProp GF) }} ⊢
      WP (Fork e) @ s; E {{ _v, threadToks 2 ∗ ⌜2 < threadBound GF⌝ }} := by
  iintro ⟨Htok, He⟩
  iapply wp_fork_tok
  inext
  iintro Hnew
  iframe He
  icases threadToks_add_one_lt 1 $$ [Hnew Htok] with ⟨%Hlt, Htoks⟩
  · iframe
  iframe Htoks
  ipureintro; exact Hlt

end counter

/-! ## Picking the bound at adequacy time

A client whose WP proof assumes `threadBound GF ≤ 2 ^ 31` (e.g. through
`wp_counter_register`) instantiates `goose_adequacy` with `T = 2 ^ 31` and gets
safety for executions along which fewer than `2 ^ 31` threads are live (and of
fewer than `N` steps, for the time-receipt bound `N` of its choice). -/

section adequacy
variable [GooseExts] [GooseInterp]
variable [GooseSemantics] [GoGlobalContext] {GF : BundledGFunctors}

example [GooseGpreS GF] (N : Nat) (e : Expr) (σ : state) (g : GlobalState) (φ : val → Prop)
    (hφ : ∀ p, ¬ φ (PanicV p))
    (Hinitg : extsInitgP g.globalWorld) (Hinit : extsInitP σ.world g.globalWorld)
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      threadBound GF ≤ 2 ^ 31 →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      hG.goose_localGS.goose_env = σ.env →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world -∗
        ownGoState σ.goState.packageState -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }})
    (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState)
    (Hsteps : RealNsteps n ([e], ((σ, g) : CfgState)) κs (t2, σ2)) (Hn : n < N)
    (Hthreads : σ.threads = 1)
    (Hlive : RealThreadsBelow (2 ^ 31) n ([e], ((σ, g) : CfgState))) :
    (∀ v t2', t2 = Val v :: t2' → φ v) ∧ (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧
      (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) :=
  goose_adequacy N (2 ^ 31) e σ g φ hφ Hinitg Hinit
    (@fun hG _ HT Hlctx Henv => Hwp (hG := hG) (Nat.le_of_eq HT) Hlctx Henv) n κs t2 σ2 Hsteps Hn
    Hthreads Hlive

/-- The same with the bound as an instance (`ProgramLogic/Bounds.lean`): the WP proof assumes
`[ThreadBoundLe GF (2 ^ 31)]` (here it derives the premise of `wp_counter_register` from it; the
specs between such a proof and the adequacy theorem need not mention the bound), and the
adequacy theorem gives the instance from its `threadBound GF = T` (`ThreadBoundLe.of_eq`). -/
example [GooseGpreS GF] (N : Nat) (e : Expr) (σ : state) (g : GlobalState) (φ : val → Prop)
    (hφ : ∀ p, ¬ φ (PanicV p))
    (Hinitg : extsInitgP g.globalWorld) (Hinit : extsInitP σ.world g.globalWorld)
    (Hwp : ∀ [hG : HeapGS .hasLC GF] [ThreadBoundLe GF (2 ^ 31)],
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      hG.goose_localGS.goose_env = σ.env →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world -∗
        ownGoState σ.goState.packageState -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }})
    (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState)
    (Hsteps : RealNsteps n ([e], ((σ, g) : CfgState)) κs (t2, σ2)) (Hn : n < N)
    (Hthreads : σ.threads = 1)
    (Hlive : RealThreadsBelow (2 ^ 31) n ([e], ((σ, g) : CfgState))) :
    (∀ v t2', t2 = Val v :: t2' → φ v) ∧ (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧
      (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) :=
  goose_adequacy N (2 ^ 31) e σ g φ hφ Hinitg Hinit
    (@fun hG _ HT Hlctx Henv => @Hwp hG (ThreadBoundLe.of_eq HT) Hlctx Henv) n κs t2 σ2 Hsteps Hn
    Hthreads Hlive

/-- An instance at a smaller power of two meets a spec stated at a larger one (`pow_succ`). -/
example [HeapGS .hasLC GF] [ThreadBoundLe GF (2 ^ 29)] : ThreadBoundLe GF (2 ^ 31) := inferInstance

/-- A proof under the instance gets the premise a spec states with a larger constant. -/
example [HeapGS .hasLC GF] [ThreadBoundLe GF (2 ^ 29)] : threadBound GF ≤ 2 ^ 31 :=
  ThreadBoundLe.le_of (GF := GF) (2 ^ 29) (by decide)

end adequacy

end ThreadTokensTest

end Perennial
