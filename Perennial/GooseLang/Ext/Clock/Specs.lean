/-
Iris reasoning principles for the clock extension (`clockExt`, `Impl.lean`).

* **Real time** (global): `ownRealTime τ`, the authority over the real time `now` (in the state
  interpretation, lent to the caller's update during a reading, as Grove's `ownTime`), and
  `realTimeLb τ`, persistent: real time has reached `τ`. The ghost state is an append-only list of
  the real times so far (`realTimeAuth`), sorted, whose last element is `now`.
* **A machine's monotonic clock** (per machine, per boot; a crash allocates fresh ghost state for the
  new boot, `CrashInterp.lean`): `machineClockLb r`, this machine's monotonic clock has read at
  least `r` in this boot (signed; persistent), a monotone counter following the boot's latest
  reading; and `machineReadingAt n (v, τ)`, the boot's `n`-th reading (from 0) was the monotonic
  value `v` at real time `τ` (persistent), an append-only list of the boot's readings.
* `wp_clockNowAU`: a reading, logically atomic (as Grove's `GetTimeRange`): the caller's update
  runs at the reading's real time `τ'` with `ownRealTime τ'`, learns the reading `mono` (at least
  every bound held), its place `n` in the boot's readings and the previous one `(v, τ)` with
  `v ≤ mono` and `τ ≤ τ'`, and gets back `machineClockLb mono` and `realTimeLb τ'`.
  `wp_clockNow` is its plain form (some reading at least the bound held).
* The log has no ghost state: no spec speaks of it (it is for assumptions about executions,
  `clockLog`).
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.GooseLang.Ext.Clock.Impl
public import Perennial.Golang.Theory.PostLifting
public import Perennial.Ghost.MonoNat
public import Perennial.Ghost.MonoList

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- Rationals are countable (for the ghost lists of real times). -/
instance Rat.posCountable : Pos.Countable Rat :=
  .ofInjective (fun q => Pos.Countable.encode (q.num, (q.den : Int))) (by
    intro a b h
    have h' : (a.num, (a.den : Int)) = (b.num, (b.den : Int)) := Pos.encode_inj h
    simp only [Prod.mk.injEq] at h'
    exact Rat.ext h'.1 (by exact_mod_cast h'.2))

/-- The ghost counter's value for a monotonic reading `x`: `x + 2^63` (signed), a `Nat`. -/
def clockReadingEnc (x : w64) : Nat := (sint.Z x + 2 ^ 63).toNat

theorem clockReadingEnc_le_iff (x y : w64) :
    clockReadingEnc x ≤ clockReadingEnc y ↔ sint.Z x ≤ sint.Z y := by
  have hx : -2 ^ 63 ≤ x.toInt := by
    have := BitVec.le_toInt x; simpa using this
  have hy : -2 ^ 63 ≤ y.toInt := by
    have := BitVec.le_toInt y; simpa using this
  unfold clockReadingEnc sint.Z
  omega

theorem clockReadingEnc_min : clockReadingEnc clockMinReading = 0 := by
  decide

/-- A sorted list's elements are at most its last one. -/
theorem le_of_sorted_last {ts : List Rat} {τ t : Rat} (hs : ts.Pairwise (· ≤ ·))
    (hl : ts.getLast? = some τ) (ht : t ∈ ts) : t ≤ τ := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rcases List.mem_append.mp ht with ht | ht
  · exact (List.pairwise_append.mp hs).2.2 t ht τ (List.mem_singleton_self τ)
  · rw [List.mem_singleton.mp ht]; exact Rat.le_refl

/-- Appending a value at least the last keeps a list sorted. -/
theorem sorted_append_last {ts : List Rat} {τ τ' : Rat} (hs : ts.Pairwise (· ≤ ·))
    (hl : ts.getLast? = some τ) (h : τ ≤ τ') : (ts ++ [τ']).Pairwise (· ≤ ·) := by
  refine List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton.mp hb]
  exact Rat.le_trans (le_of_sorted_last hs hl ha) h

/-- A reading's real time can always be chosen: at least `a` (the real time) and the machine's
previous reading's, if any. -/
theorem clock_real_choice (a : Rat) (o : Option Rat) : ∃ t, a ≤ t ∧ ∀ r, o = some r → r ≤ t := by
  cases o with
  | none => exact ⟨a, Rat.le_refl, fun _ h => nomatch h⟩
  | some r =>
    rcases (Rat.le_total : a ≤ r ∨ r ≤ a) with h | h
    · exact ⟨r, h, fun r' e => by cases e; exact Rat.le_refl⟩
    · exact ⟨a, Rat.le_refl, fun r' e => by cases e; exact h⟩

/-! ## The ghost state -/

/-- The ghost state of a machine's clock (of one boot): a monotone counter (`name`) following the
latest monotonic reading, and the list of the boot's readings with their real times (`histName`). -/
structure ClockGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName
  histName : GName

/-- The shared ghost state of the clocks: the list of real times (`timeName`). -/
structure ClockGlobalGS (GF : BundledGFunctors) where
  allG : AllG GF
  timeName : GName

section ghost
variable {GF : BundledGFunctors}

/-- The boot's readings `hist` agree with the machine's state `s`: none before the boot's first
reading, else the last is `(s.last, τ)` for `s.lastReal = some τ`. -/
def clockHistOk (s : ClockLocal) (hist : List (w64 × Rat)) : Prop :=
  match s.lastReal with
  | none => hist = []
  | some τ => hist.getLast? = some (s.last, τ)

/-- The readings to start a boot's ghost state with, from its state `s`. -/
def clockHist0 (s : ClockLocal) : List (w64 × Rat) :=
  match s.lastReal with
  | none => []
  | some τ => [(s.last, τ)]

theorem clockHistOk_hist0 (s : ClockLocal) : clockHistOk s (clockHist0 s) := by
  unfold clockHistOk clockHist0
  cases s.lastReal <;> rfl

/-- The interpretation of a machine's clock state `s`: the counter follows its latest monotonic
reading of the boot, and the readings' list agrees with it. -/
def clockLocalCtx (hL : ClockGS GF) (s : ClockLocal) : IProp GF :=
  letI := hL.allG
  iprop(monoNatAuthOwn hL.name 1 (clockReadingEnc s.last) ∗
    ∃ hist : List (w64 × Rat), monoListAuthOwn hL.histName 1 hist ∗ ⌜clockHistOk s hist⌝)

/-- The real time is `τ`: the authority over the sorted list of real times, which ends at `τ`. -/
def realTimeAuth (hG : ClockGlobalGS GF) (τ : Rat) : IProp GF :=
  letI := hG.allG
  iprop(∃ ts : List Rat, monoListAuthOwn hG.timeName 1 ts ∗
    ⌜ts.getLast? = some τ ∧ ts.Pairwise (· ≤ ·)⌝)

/-- Real time has reached `τ` (persistent). -/
def realTimeLbG (hG : ClockGlobalGS GF) (τ : Rat) : IProp GF :=
  letI := hG.allG
  iprop(∃ ts : List Rat, monoListLbOwn hG.timeName ts ∗ ⌜∃ t, t ∈ ts ∧ τ ≤ t⌝)

theorem clock_local_init (hPre : AllG GF) (s : ClockLocal) :
    ⊢@{IProp GF} |==> ∃ hL : ClockGS GF, clockLocalCtx hL s ∗ iprop(True) := by
  letI := hPre
  imod mono_nat_own_alloc (GF := GF) (clockReadingEnc s.last) with ⟨%γ, Ha, -⟩
  imod mono_list_own_alloc (GF := GF) (clockHist0 s) with ⟨%γh, Hh, -⟩
  imodintro
  iexists (⟨hPre, γ, γh⟩ : ClockGS GF)
  isplitl [Ha Hh]
  · unfold clockLocalCtx
    iframe Ha
    iexists clockHist0 s
    iframe Hh
    ipureintro; exact clockHistOk_hist0 s
  · itrivial

theorem clock_global_init (hPre : AllG GF) (g : ClockGlobal) :
    ⊢@{IProp GF} |==> ∃ hG : ClockGlobalGS GF, realTimeAuth hG g.now ∗ iprop(True) := by
  letI := hPre
  imod mono_list_own_alloc (GF := GF) [g.now] with ⟨%γ, Ha, -⟩
  imodintro
  iexists (⟨hPre, γ⟩ : ClockGlobalGS GF)
  isplitl [Ha]
  · unfold realTimeAuth
    iexists [g.now]
    iframe Ha
    ipureintro; exact ⟨rfl, List.pairwise_singleton _ _⟩
  · itrivial

end ghost

/-- The ghost state of the clock: a counter and a list of readings per machine and boot, and the
real times shared. It makes no assumption on the initial states. -/
instance clock_interp : ExtInterp clockExt where
  LocalGS := ClockGS
  GlobalGS := ClockGlobalGS
  localCtx := clockLocalCtx
  globalCtx hG g := realTimeAuth hG g.now
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart _ _ := iprop(True)
  localStart _ _ := iprop(True)
  global_init _ hPre g _ := clock_global_init hPre g
  local_init _ hPre s _ _ := clock_local_init hPre s

/-- The ghost state makes no assumption on the initial states. -/
instance clock_init_compat : ExtInitCompat clockExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

/-! ## Specs, for a program whose extensions include the clock -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [hX : HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- The ghost state of this machine's clock (of the current boot). -/
abbrev gooseClockGS : ClockGS GF := (extLocalGS clockExt (L := L) : clock_interp.LocalGS GF)

/-- The shared ghost state of the clocks. -/
abbrev gooseClockGlobalGS : ClockGlobalGS GF :=
  (extGlobalGS clockExt (G := G) : clock_interp.GlobalGS GF)

/-- **This machine's monotonic clock has read at least `r` in this boot** (signed; persistent). -/
def machineClockLb (r : w64) : IProp GF :=
  letI := (gooseClockGS (L := L)).allG
  monoNatLbOwn (gooseClockGS (L := L)).name (clockReadingEnc r)

/-- **This boot's `n`-th reading** (from 0) was the monotonic value `vτ.1` at the real time `vτ.2`
(persistent). -/
def machineReadingAt (n : Nat) (vτ : w64 × Rat) : IProp GF :=
  letI := (gooseClockGS (L := L)).allG
  monoListIdxOwn (gooseClockGS (L := L)).histName n vτ

/-- **The real time is `τ`**: its authority, which the state interpretation holds and lends to the
update of a reading (`wp_clockNowAU`). -/
def ownRealTime (τ : Rat) : IProp GF := realTimeAuth (gooseClockGlobalGS (G := G)) τ

/-- **Real time has reached `τ`** (persistent). -/
def realTimeLb (τ : Rat) : IProp GF := realTimeLbG (gooseClockGlobalGS (G := G)) τ

instance machineClockLb_persistent (r : w64) : Persistent (machineClockLb (L := L) r) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb; infer_instance

instance machineClockLb_timeless (r : w64) : Timeless (machineClockLb (L := L) r) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb; infer_instance

instance machineReadingAt_persistent (n : Nat) (vτ : w64 × Rat) :
    Persistent (machineReadingAt (L := L) n vτ) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineReadingAt; infer_instance

instance realTimeLb_persistent (τ : Rat) : Persistent (realTimeLb (G := G) τ) := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold realTimeLb realTimeLbG; infer_instance

/-- Every boot has a first bound: `clockMinReading` (`int64`'s minimum), below every reading. -/
theorem machineClockLb_min : ⊢ |==> machineClockLb (L := L) clockMinReading := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb
  rw [clockReadingEnc_min]
  exact monoNatLbOwn_0 _

/-- A bound is a bound of every smaller reading. -/
theorem machineClockLb_le {r r' : w64} (h : sint.Z r' ≤ sint.Z r) :
    machineClockLb (L := L) r ⊢ machineClockLb r' := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb
  iintro H
  iapply monoNatLbOwn_le _ ((clockReadingEnc_le_iff r' r).mpr h) $$ H

/-- A boot's reading is unique. -/
theorem machineReadingAt_agree (n : Nat) (a b : w64 × Rat) :
    machineReadingAt (L := L) n a ∗ machineReadingAt n b ⊢ ⌜a = b⌝ := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineReadingAt
  iintro ⟨H1, H2⟩
  iapply mono_list_idx_agree $$ H1 H2

/-- A bound of the real time is below it. -/
theorem realTimeLb_valid (τ τ0 : Rat) :
    ownRealTime (G := G) τ ∗ realTimeLb τ0 ⊢ ⌜τ0 ≤ τ⌝ := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold ownRealTime realTimeLb realTimeAuth realTimeLbG
  iintro ⟨⟨%ts, Ha, %Hts⟩, ⟨%ls, Hl, %Hls⟩⟩
  ihave %Hp := mono_list_auth_lb_valid _ _ _ _ $$ Ha Hl
  ipureintro
  obtain ⟨t, ht, hle⟩ := Hls
  exact Rat.le_trans hle (le_of_sorted_last Hts.2 Hts.1 (Hp.2.subset ht))

/-- The real time is a bound of itself. -/
theorem ownRealTime_lb (τ : Rat) : ownRealTime (G := G) τ ⊢ realTimeLb τ := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold ownRealTime realTimeLb realTimeAuth realTimeLbG
  iintro ⟨%ts, Ha, %Hts⟩
  ihave Hl := monoListLbOwn_get _ _ _ $$ Ha
  iexists ts
  iframe Hl
  ipureintro
  exact ⟨τ, List.mem_of_getLast? Hts.1, Rat.le_refl⟩

/-- A bound of the real time is one of every earlier time. -/
theorem realTimeLb_le {τ τ' : Rat} (h : τ' ≤ τ) : realTimeLb (G := G) τ ⊢ realTimeLb τ' := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold realTimeLb realTimeLbG
  iintro ⟨%ts, Hl, %Hts⟩
  iexists ts
  iframe Hl
  ipureintro
  obtain ⟨t, ht, hle⟩ := Hts
  exact ⟨t, ht, Rat.le_trans h hle⟩

/-- Real time moves forward. -/
theorem ownRealTime_update {τ τ' : Rat} (h : τ ≤ τ') :
    ownRealTime (G := G) τ ⊢ |==> ownRealTime τ' := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold ownRealTime realTimeAuth
  iintro ⟨%ts, Hts, %Hts⟩
  imod monoListAuthOwn_update_app [τ'] $$ Hts with ⟨Hts, -⟩
  imodintro
  iexists ts ++ [τ']
  iframe Hts
  ipureintro
  exact ⟨by simp, sorted_append_last Hts.2 Hts.1 h⟩

theorem clock_local_ctx_eq (σ : ClockLocal) :
    ExtInterp.localCtx (E := clockExt) (extLocalGS clockExt) σ ⊣⊢
      clockLocalCtx (gooseClockGS (L := L)) σ := .rfl

theorem clock_global_ctx_eq (g : ClockGlobal) :
    ExtInterp.globalCtx (E := clockExt) (extGlobalGS clockExt) g ⊣⊢
      ownRealTime (G := G) g.now := .rfl

/-- **A clock reading, logically atomic**: some wall clock `(sec, nsec)`, `nsec` in `[0, 1e9)`, and
a monotonic reading `mono` at least the bound `r` held, at the real time `τ'`. The caller's update
runs at the reading with the real time's authority `ownRealTime τ'`, the reading's place `n` among
the boot's readings (`machineReadingAt n (mono, τ')`) and the previous one, `(v, τ)` with
`v ≤ mono` and `τ ≤ τ'` (none if `n = 0`); its continuation gets `machineClockLb mono` and
`realTimeLb τ'`. -/
theorem wp_clockNowAU [GoGlobalContext] (r : w64) (Φ : val → IProp GF) :
    machineClockLb (L := L) r -∗
    ▷ (∀ (sec : w64) (nsec : w32) (mono : w64) (τ' : Rat) (n : Nat),
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ -∗ ⌜sint.Z r ≤ sint.Z mono⌝ -∗
      machineReadingAt (L := L) n (mono, τ') -∗
      (⌜n = 0⌝ ∨ ∃ (v : w64) (τ : Rat), machineReadingAt (L := L) (n - 1) (v, τ) ∗
        ⌜sint.Z v ≤ sint.Z mono ∧ τ ≤ τ'⌝) -∗
      ownRealTime (G := G) τ' ={E}=∗ ownRealTime (G := G) τ' ∗
        (machineClockLb (L := L) mono -∗ realTimeLb (G := G) τ' -∗
          Φ (PairV (PairV #sec #nsec) #mono))) -∗
    WP (ExternalOp clockExtName "now" (Val #())) @ s; E {{ Φ }} := by
  iintro #Hlb HΦ
  iapply wp_extStep (X := clockExt) "now" #() Φ (GoGlobalContext.intoVal_not_panic _)
  iintro %h %σ %g Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    obtain ⟨t, ht, htl⟩ := clock_real_choice g.now σ.lastReal
    exact ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, σ.last, t, by decide, by decide, Int.le_refl _,
      ht, htl, rfl, rfl, rfl⟩
  inext
  iintro %e' %h' %σ' %g' %Hst _
  obtain ⟨rfl, -, sec, nsec, mono, τ', Hn0, Hn1, Hle, Hτg, Hτl, rfl, rfl, rfl⟩ := Hst
  imod Hclose
  icases (clock_local_ctx_eq (L := L) σ).mp $$ Hl with Hl
  icases (clock_global_ctx_eq (G := G) g).mp $$ Hg with Hg
  -- the counter
  letI := (gooseClockGS (L := L)).allG
  unfold clockLocalCtx
  icases Hl with ⟨Ha, %hist, Hh, %Hhist⟩
  unfold machineClockLb
  ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ Ha Hlb
  imod mono_nat_own_update (clockReadingEnc mono)
    ((clockReadingEnc_le_iff σ.last mono).mpr Hle) $$ Ha with ⟨Ha, #Hlb'⟩
  -- the boot's readings
  ihave #Hhl := monoListLbOwn_get _ _ _ $$ Hh
  imod monoListAuthOwn_update_app [(mono, τ')] $$ Hh with ⟨Hh, #Hhl'⟩
  ihave #Hn : machineReadingAt (L := L) hist.length (mono, τ') $$ [Hhl']
  · unfold machineReadingAt
    iapply monoListIdxOwn_get (l := hist ++ [(mono, τ')]) hist.length (mono, τ') (by simp) $$ Hhl'
  ihave Hprev : iprop(⌜hist.length = 0⌝ ∨ ∃ (v : w64) (τ : Rat),
      machineReadingAt (L := L) (hist.length - 1) (v, τ) ∗
      ⌜sint.Z v ≤ sint.Z mono ∧ τ ≤ τ'⌝) $$ [Hhl]
  · unfold clockHistOk at Hhist
    revert Hhist
    cases hlr : σ.lastReal with
    | none =>
      intro Hhist
      ileft; ipureintro; rw [Hhist]; rfl
    | some τ =>
      intro Hhist
      iright
      iexists σ.last, τ
      isplitl
      · unfold machineReadingAt
        iapply monoListIdxOwn_get _ _ ?_ $$ Hhl
        obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp Hhist
        subst hl
        simp
      · ipureintro; exact ⟨Hle, Hτl τ hlr⟩
  -- the real time
  imod ownRealTime_update (G := G) Hτg $$ Hg with Hown
  imod HΦ $$ %sec %nsec %mono %τ' %hist.length %(And.intro Hn0 Hn1)
    %(Int.le_trans ((clockReadingEnc_le_iff r σ.last).mp Hv.2) Hle) Hn Hprev Hown
    with ⟨Hown, HΦ⟩
  ihave #Hrt := ownRealTime_lb (G := G) τ' $$ Hown
  imodintro
  iframe Hheap
  isplitl [Ha Hh]
  · iapply (clock_local_ctx_eq (L := L) _).mpr
    unfold clockLocalCtx
    iframe Ha
    iexists hist ++ [(mono, τ')]
    iframe Hh
    ipureintro
    show clockHistOk { σ with machine := _, last := mono, lastReal := some τ' } _
    unfold clockHistOk
    simp
  isplitl [Hown]
  · iapply (clock_global_ctx_eq (G := G) _).mpr
    iexact Hown
  iapply wp_value'
  iapply HΦ $$ Hlb' Hrt

/-- **A clock reading**: some wall clock `(sec, nsec)`, `nsec` in `[0, 1e9)`, and a monotonic
reading `mono` at least the bound `r` held, with the new bound `mono` (`wp_clockNowAU`'s plain
form). -/
theorem wp_clockNow [GoGlobalContext] (r : w64) :
    {{ machineClockLb (L := L) r }} (ExternalOp clockExtName "now" (Val #())) @ s; E
    {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
      machineClockLb mono }} := by
  iintro %Φ #Hlb HΦ
  iapply wp_clockNowAU r Φ $$ Hlb
  inext
  iintro %sec %nsec %mono %τ' %n %Hn %Hle - - Hown
  imodintro
  iframe Hown
  iintro #Hlb' -
  iapply HΦ
  iframe Hlb'
  ipureintro
  exact ⟨Hn, Hle⟩

end lifting

end Perennial
