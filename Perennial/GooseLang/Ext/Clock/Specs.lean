/-
Iris reasoning principles for the clock extension (`clockExt`, `Impl.lean`).

* **Real time** (global): `ownRealTime τ`, the authority over the real time `now` (in the state
  interpretation, lent to the caller's update during a reading, as Grove's `ownTime`), and
  `realTimeLb τ`, persistent: real time has reached `τ`. The ghost state is an append-only list of
  the real times so far (`realTimeAuth`), sorted, whose last element is `now`.
* **A machine's monotonic clock** (per machine, per boot; a crash allocates fresh ghost state for the
  new boot, `CrashInterp.lean`): `machineClockLb r`, this machine's monotonic clock has read at
  least `r` in this boot (signed; persistent), a monotone counter following the boot's latest
  reading; `machineHist l`, the boot's readings so far start with `l` (persistent), and
  `machineReadingAt n (v, τ)`, the boot's `n`-th reading (from 0) was the monotonic value `v` at real
  time `τ` (persistent): an append-only list, the boot's readings of the machine's state
  (`ClockLocal.hist`), which the state interpretation ties to it.
* **Any semantics of the clock that admits a reading where the clock's does** (`ClockSemOk`): its
  steps are the clock's (`ClockStep`), or a proof-only stall (the call steps to itself, nothing
  changing), and it has one from every state; its crashes empty the boot's readings, and so do its
  initial states. `clock_semantics` is one; so is the clock's semantics restricted by a condition on
  the readings, with a stall where the condition leaves none (`clockSemStall`, `Restrict.lean`): the
  proof device for an assumption about the clocks (a drift bound), as the file extension's
  `fsSemStall` in etcd-grove. The specs hold over any of them; what a proof over one may use of its
  steps is `ClockStepSat R` (every reading `p` it takes after the boot's readings `hist` has
  `R hist p`).
* `wp_clockNowAU`: a reading, logically atomic (as Grove's `GetTimeRange`): the caller's update
  runs at the reading's real time `τ'` with `ownRealTime τ'`, learns the reading `mono` (at least
  every bound held), the boot's readings before it `hist` (`mono` and `τ'` at least each of theirs),
  `R hist (mono, τ')` for every `R` the semantics satisfies, and `machineHist (hist ++ [(mono, τ')])`,
  and gets back `machineClockLb mono` and `realTimeLb τ'`. `wp_clockNow` is its plain form (some
  reading at least the bound held).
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

/-- `int64`'s minimum, below or equal to every reading: the bound before a boot's first reading. -/
abbrev clockMinReading : w64 := W64 (2 ^ 63)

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

/-- A boot's readings are sorted: monotonic values and real times both non-decreasing. -/
def clockSorted (l : List (w64 × Rat)) : Prop :=
  l.Pairwise (fun a b => sint.Z a.1 ≤ sint.Z b.1 ∧ a.2 ≤ b.2)

/-- The boot's latest monotonic reading (`clockMinReading` before its first). -/
def clockLastMono (l : List (w64 × Rat)) : w64 :=
  match l.getLast? with
  | some p => p.1
  | none => clockMinReading

theorem clockMinReading_le (x : w64) : sint.Z clockMinReading ≤ sint.Z x :=
  (clockReadingEnc_le_iff _ _).mp (by rw [clockReadingEnc_min]; exact Nat.zero_le _)

theorem clockLastMono_append (l : List (w64 × Rat)) (m : w64) (τ : Rat) :
    clockLastMono (l ++ [(m, τ)]) = m := by
  simp [clockLastMono]

/-- A reading bounded by the boot's last reading is bounded by its latest monotonic value. -/
theorem clockLastMono_le {l : List (w64 × Rat)} {mono : w64} {τ' : Rat}
    (h : ∀ m τ, l.getLast? = some (m, τ) → sint.Z m ≤ sint.Z mono ∧ τ ≤ τ') :
    sint.Z (clockLastMono l) ≤ sint.Z mono := by
  cases hq : l.getLast? with
  | none => simp only [clockLastMono, hq]; exact clockMinReading_le mono
  | some q => simp only [clockLastMono, hq]; exact (h q.1 q.2 (by rw [hq])).1

/-- A sorted list of readings is bounded by its last. -/
theorem clockSorted_le_last {l : List (w64 × Rat)} {q p : w64 × Rat} (hs : clockSorted l)
    (hl : l.getLast? = some q) (hp : p ∈ l) : sint.Z p.1 ≤ sint.Z q.1 ∧ p.2 ≤ q.2 := by
  obtain ⟨l0, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.pairwise_append.mp hs).2.2 p hp q (List.mem_singleton_self q)
  · rw [List.mem_singleton.mp hp]; exact ⟨Int.le_refl _, Rat.le_refl⟩

/-- A reading bounded by the boot's last reading is bounded by every reading of the boot. -/
theorem clock_hist_bound {l : List (w64 × Rat)} {mono : w64} {τ' : Rat} (hs : clockSorted l)
    (h : ∀ m τ, l.getLast? = some (m, τ) → sint.Z m ≤ sint.Z mono ∧ τ ≤ τ') :
    ∀ p ∈ l, sint.Z p.1 ≤ sint.Z mono ∧ p.2 ≤ τ' := by
  intro p hp
  cases hq : l.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hq; subst hq; cases hp
  | some q =>
    have h1 := clockSorted_le_last hs hq hp
    have h2 := h q.1 q.2 (by rw [hq])
    exact ⟨Int.le_trans h1.1 h2.1, Rat.le_trans h1.2 h2.2⟩

/-- Appending a reading bounded by every reading keeps the readings sorted. -/
theorem clockSorted_append {l : List (w64 × Rat)} {mono : w64} {τ' : Rat} (hs : clockSorted l)
    (h : ∀ p ∈ l, sint.Z p.1 ≤ sint.Z mono ∧ p.2 ≤ τ') : clockSorted (l ++ [(mono, τ')]) := by
  refine List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton.mp hb]
  exact h a ha

/-- The clock has a reading from every state: the wall clock zero, the boot's last monotonic value
(zero for its first) at the later of the real time and the boot's last reading's. -/
theorem clock_step_exists [GooseExts] [GoGlobalContext] (h : GMap Loc (NonAtomic val))
    (s : ClockLocal) (g : ClockGlobal) : ∃ e' h' s' g', ClockStep "now" #() h s g e' h' s' g' := by
  cases hq : s.hist.getLast? with
  | none =>
    refine ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, W64 0, g.now, by decide, by decide, Rat.le_refl,
      ?_, rfl, rfl, rfl⟩
    intro m τ he; rw [hq] at he; cases he
  | some q =>
    rcases (Rat.le_total : g.now ≤ q.2 ∨ q.2 ≤ g.now) with hr | hr
    · refine ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, q.1, q.2, by decide, by decide, hr, ?_, rfl, rfl,
        rfl⟩
      intro m τ he; rw [hq] at he; cases he; exact ⟨Int.le_refl _, Rat.le_refl⟩
    · refine ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, q.1, g.now, by decide, by decide, Rat.le_refl, ?_,
        rfl, rfl, rfl⟩
      intro m τ he; rw [hq] at he; cases he; exact ⟨Int.le_refl _, hr⟩

/-! ## The semantics the specs hold over -/

/-- **`S` admits a reading where the clock's semantics does**: its steps are the clock's
(`ClockStep`) or a proof-only stall (the call steps to itself, the heap and the states unchanged),
it has a reading step from every state, and its crashes and initial states have no readings of the
boot. `clock_semantics` is one; `clockSemStall R` (`Restrict.lean`) is another. -/
class ClockSemOk [S : ExtSemantics clockExt] : Prop where
  step_sub : ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (s : ClockLocal) (g : ClockGlobal) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal) (g' : ClockGlobal),
    S.step tf o v h s g e' h' s' g' →
      ClockStep o v h s g e' h' s' g' ∨
      (e' = ExternalOp clockExtName o (Val v) ∧ h' = h ∧ s' = s ∧ g' = g)
  step_ex : ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (h : GMap Loc (NonAtomic val))
    (s : ClockLocal) (g : ClockGlobal), ∃ e' h' s' g', S.step tf "now" #() h s g e' h' s' g'
  crash_hist : ∀ s s', S.crash s s' → s'.hist = []
  init_hist : ∀ s g, S.initLocal s g → s.hist = []

instance clock_semantics_ok : @ClockSemOk clock_semantics where
  step_sub _ _ _ _ _ _ _ _ _ hs := .inl hs
  step_ex h s g := clock_step_exists h s g
  crash_hist _ _ hc := hc.2.2
  init_hist _ _ hi := hi.2.2

/-- **Every reading of `S` satisfies `R`**: a reading `p` that `S` takes after the boot's readings
`hist` has `R hist p`. What a proof over a restricted semantics (`clockSemStall R`) may use of it. -/
def ClockStepSat (R : List (w64 × Rat) → w64 × Rat → Prop) [S : ExtSemantics clockExt] : Prop :=
  ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (h : GMap Loc (NonAtomic val)) (s : ClockLocal)
    (g : ClockGlobal) (e' : Expr) (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal)
    (g' : ClockGlobal) (p : w64 × Rat),
    S.step tf "now" #() h s g e' h' s' g' → s'.hist = s.hist ++ [p] → R s.hist p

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

/-- The interpretation of a machine's clock state `s`: the counter follows the boot's latest
monotonic reading, and the ghost list of the boot's readings is the state's, which are sorted. -/
def clockLocalCtx (hL : ClockGS GF) (s : ClockLocal) : IProp GF :=
  letI := hL.allG
  iprop(monoNatAuthOwn hL.name 1 (clockReadingEnc (clockLastMono s.hist)) ∗
    monoListAuthOwn hL.histName 1 s.hist ∗ ⌜clockSorted s.hist⌝)

/-- The interpretation of a state after a reading `(m, τ)`, from the counter at `m` and the list
with the reading appended. -/
theorem clockLocalCtx_step (hL : ClockGS GF) (s s' : ClockLocal) (m : w64) (τ : Rat)
    (hs : s'.hist = s.hist ++ [(m, τ)]) (hsort : clockSorted s'.hist) :
    (letI := hL.allG; iprop(monoNatAuthOwn hL.name 1 (clockReadingEnc m) ∗
      monoListAuthOwn hL.histName 1 (s.hist ++ [(m, τ)]))) ⊢ clockLocalCtx hL s' := by
  letI := hL.allG
  unfold clockLocalCtx
  rw [hs, clockLastMono_append]
  rw [hs] at hsort
  iintro ⟨Ha, Hh⟩
  iframe Ha
  iframe Hh
  ipureintro; exact hsort

/-- The real time is `τ`: the authority over the sorted list of real times, which ends at `τ`. -/
def realTimeAuth (hG : ClockGlobalGS GF) (τ : Rat) : IProp GF :=
  letI := hG.allG
  iprop(∃ ts : List Rat, monoListAuthOwn hG.timeName 1 ts ∗
    ⌜ts.getLast? = some τ ∧ ts.Pairwise (· ≤ ·)⌝)

/-- Real time has reached `τ` (persistent). -/
def realTimeLbG (hG : ClockGlobalGS GF) (τ : Rat) : IProp GF :=
  letI := hG.allG
  iprop(∃ ts : List Rat, monoListLbOwn hG.timeName ts ∗ ⌜∃ t, t ∈ ts ∧ τ ≤ t⌝)

theorem clock_local_init (hPre : AllG GF) (s : ClockLocal) (hs : clockSorted s.hist) :
    ⊢@{IProp GF} |==> ∃ hL : ClockGS GF, clockLocalCtx hL s ∗ iprop(True) := by
  letI := hPre
  imod mono_nat_own_alloc (GF := GF) (clockReadingEnc (clockLastMono s.hist)) with ⟨%γ, Ha, -⟩
  imod mono_list_own_alloc (GF := GF) s.hist with ⟨%γh, Hh, -⟩
  imodintro
  iexists (⟨hPre, γ, γh⟩ : ClockGS GF)
  isplitl [Ha Hh]
  · unfold clockLocalCtx
    iframe Ha
    iframe Hh
    ipureintro; exact hs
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
real times shared. A machine starts with its boot's readings sorted (`initP`; every semantics with
`ClockSemOk` starts with none). -/
instance clock_interp : ExtInterp clockExt where
  LocalGS := ClockGS
  GlobalGS := ClockGlobalGS
  localCtx := clockLocalCtx
  globalCtx hG g := realTimeAuth hG g.now
  PreG := AllG
  initgP _ := True
  initP s _ := clockSorted s.hist
  globalStart _ _ := iprop(True)
  localStart _ _ := iprop(True)
  global_init _ hPre g _ := clock_global_init hPre g
  local_init _ hPre s _ hs := clock_local_init hPre s hs

/-- The initial states of a semantics with `ClockSemOk` have no readings, so sorted ones. -/
instance clock_init_compat [S : ExtSemantics clockExt] [ClockSemOk] : ExtInitCompat clockExt where
  initgP_of_init _ _ := trivial
  initP_of_init s g hi := by
    show clockSorted s.hist
    rw [ClockSemOk.init_hist s g hi]; exact List.Pairwise.nil

/-! ## Specs, for a program whose extensions include the clock -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [S : ExtSemantics clockExt] [ClockSemOk]
variable [hX : HasExt clockExt]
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

/-- **The boot's readings so far start with `l`** (persistent). -/
def machineHist (l : List (w64 × Rat)) : IProp GF :=
  letI := (gooseClockGS (L := L)).allG
  monoListLbOwn (gooseClockGS (L := L)).histName l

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

instance machineHist_persistent (l : List (w64 × Rat)) :
    Persistent (machineHist (L := L) l) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineHist; infer_instance

/-- The readings of `machineHist l` are the boot's. -/
theorem machineHist_idx {l : List (w64 × Rat)} (n : Nat) (vτ : w64 × Rat) (h : l[n]? = some vτ) :
    machineHist (L := L) l ⊢ machineReadingAt n vτ := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineHist machineReadingAt
  iintro H
  iapply monoListIdxOwn_get n vτ h $$ H

/-- Two lists of the boot's readings are one a prefix of the other. -/
theorem machineHist_prefix (l l' : List (w64 × Rat)) :
    machineHist (L := L) l ∗ machineHist l' ⊢ ⌜l <+: l' ∨ l' <+: l⌝ := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineHist
  iintro ⟨H1, H2⟩
  iapply mono_list_lb_valid _ l l' $$ H1 H2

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
runs at the reading with the real time's authority `ownRealTime τ'`, the boot's readings before it
`hist`, each at most `(mono, τ')`, the facts `R hist (mono, τ')` of the semantics' readings
(`ClockStepSat R`), and the boot's readings `machineHist (hist ++ [(mono, τ')])`; its continuation
gets `machineClockLb mono` and `realTimeLb τ'`. Over a semantics with a proof-only stall (`ClockSemOk`),
a stalled call is the same call again (Löb induction). -/
theorem wp_clockNowAU [GoGlobalContext] (r : w64) (Φ : val → IProp GF) :
    machineClockLb (L := L) r -∗
    ▷ (∀ (sec : w64) (nsec : w32) (mono : w64) (τ' : Rat) (hist : List (w64 × Rat)),
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ -∗ ⌜sint.Z r ≤ sint.Z mono⌝ -∗
      ⌜∀ p ∈ hist, sint.Z p.1 ≤ sint.Z mono ∧ p.2 ≤ τ'⌝ -∗
      ⌜∀ R : List (w64 × Rat) → w64 × Rat → Prop, ClockStepSat R → R hist (mono, τ')⌝ -∗
      machineHist (L := L) (hist ++ [(mono, τ')]) -∗
      ownRealTime (G := G) τ' ={E}=∗ ownRealTime (G := G) τ' ∗
        (machineClockLb (L := L) mono -∗ realTimeLb (G := G) τ' -∗
          Φ (PairV (PairV #sec #nsec) #mono))) -∗
    WP (ExternalOp clockExtName "now" (Val #())) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro #Hlb HΦ
  iapply wp_extStep (X := clockExt) "now" #() Φ (GoGlobalContext.intoVal_not_panic _)
  iintro %h %σ %g Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ClockSemOk.step_ex h σ g
  inext
  iintro %e' %h' %σ' %g' %Hst _
  imod Hclose
  rcases ClockSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst with Hc | ⟨rfl, rfl, rfl, rfl⟩
  case inr =>
    -- the proof-only stall: the same call again
    imodintro
    isplitl [Hheap]
    · iexact Hheap
    isplitl [Hl]
    · iexact Hl
    isplitl [Hg]
    · iexact Hg
    iapply IH $$ Hlb
    inext
    iexact HΦ
  obtain ⟨rfl, -, sec, nsec, mono, τ', Hn0, Hn1, Hτg, Hlast, rfl, rfl, rfl⟩ := Hc
  icases (clock_local_ctx_eq (L := L) σ).mp $$ Hl with Hl
  icases (clock_global_ctx_eq (G := G) g).mp $$ Hg with Hg
  letI := (gooseClockGS (L := L)).allG
  unfold clockLocalCtx
  icases Hl with ⟨Ha, Hh, %Hsorted⟩
  have Hle : sint.Z (clockLastMono σ.hist) ≤ sint.Z mono := clockLastMono_le Hlast
  have Hbound := clock_hist_bound Hsorted Hlast
  -- the counter
  unfold machineClockLb
  ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ Ha Hlb
  imod mono_nat_own_update (clockReadingEnc mono)
    ((clockReadingEnc_le_iff (clockLastMono σ.hist) mono).mpr Hle) $$ Ha with ⟨Ha, #Hlb'⟩
  -- the boot's readings
  imod monoListAuthOwn_update_app [(mono, τ')] $$ Hh with ⟨Hh, #Hhl'⟩
  ihave #Hhist : machineHist (L := L) (σ.hist ++ [(mono, τ')]) $$ [Hhl']
  · unfold machineHist
    iexact Hhl'
  -- the real time
  imod ownRealTime_update (G := G) Hτg $$ Hg with Hown
  imod HΦ $$ %sec %nsec %mono %τ' %σ.hist %(And.intro Hn0 Hn1)
    %(Int.le_trans ((clockReadingEnc_le_iff r _).mp Hv.2) Hle) %Hbound
    %(fun R hR => hR _ σ g _ _ _ _ (mono, τ') Hst rfl) Hhist Hown
    with ⟨Hown, HΦ⟩
  ihave #Hrt := ownRealTime_lb (G := G) τ' $$ Hown
  imodintro
  iframe Hheap
  isplitl [Ha Hh]
  · iapply (clock_local_ctx_eq (L := L) _).mpr
    iapply clockLocalCtx_step (gooseClockGS (L := L)) σ _ mono τ' rfl
      (clockSorted_append Hsorted Hbound)
    isplitl [Ha]
    · iexact Ha
    · iexact Hh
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
  iintro %sec %nsec %mono %τ' %hist %Hn %Hle - - - Hown
  imodintro
  iframe Hown
  iintro #Hlb' -
  iapply HΦ
  iframe Hlb'
  ipureintro
  exact ⟨Hn, Hle⟩

end lifting

end Perennial
