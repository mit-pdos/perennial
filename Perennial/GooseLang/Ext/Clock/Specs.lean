/-
Iris reasoning principles for the clock extension (`clockExt`, `Impl.lean`).

* **Real time** (global): `ownRealTime τ`, the authority over the real time `now` (in the state
  interpretation, lent to the caller's update during a reading, as Grove's `ownTime`), and
  `realTimeLb τ`, persistent: real time has reached `τ`. The ghost state is a monotone counter.
* **A machine's monotonic clock** (per machine, per boot; a crash allocates fresh ghost state for the
  new boot, `CrashInterp.lean`): `machineClockLb r`, this machine's monotonic clock has read at
  least `r` in this boot (signed; persistent), a monotone counter following the boot's last reading;
  and `machineHist l`, the boot's readings so far start with `l` (persistent): the ghost state keeps
  every reading of the boot (`sec`, `nsec`, `mono`, real time), the last agreeing with the machine's
  state, and the chain of every restriction the semantics satisfies along them (`clockChain`). Only
  the extension sees every reading of a machine (a machine's readings are not all one proof's), so
  the history is the state interpretation's.
* **Any semantics of the clock that admits a reading where the clock's does** (`ClockSemOk`): its
  steps are the clock's (`ClockStep`), or a proof-only stall (the call steps to itself, nothing
  changing), and it has one from every state. `clock_semantics` is one; so is the clock's semantics
  restricted by a condition `R prev new` on the boot's previous reading and the new one, with a stall
  where the condition leaves none (`clockSemStall`, `Restrict.lean`): the proof device for an
  assumption about the clocks (a drift bound), as the file extension's `fsSemStall` in etcd-grove.
  The specs hold over any of them; what a proof over one may use of its steps is `ClockStepSat R`
  (every reading `new = (sec, nsec, mono, real)` it takes after the boot's previous reading `prev`
  has `R prev new`).
* `wp_clockNowAU`: a reading, logically atomic (as Grove's `GetTimeRange`): the caller's update
  runs at the reading's real time `τ'` with `ownRealTime τ'`, learns the reading `mono` (at least
  every bound held), the boot's previous reading `prev` (`mono` and `τ'` at least its),
  `R prev (sec, nsec, mono, τ')` for every `R` the semantics satisfies, and the boot's readings
  `hist ++ [new]` (`machineHist`, with the chain of every such `R` along them), and gets back
  `machineClockLb mono` and `realTimeLb τ'`. `wp_clockNow` is its plain form (some reading at least the bound held).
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

theorem clockMinReading_le (x : w64) : sint.Z clockMinReading ≤ sint.Z x :=
  (clockReadingEnc_le_iff _ _).mp (by rw [clockReadingEnc_min]; exact Nat.zero_le _)

/-- The boot's last monotonic reading (`clockMinReading` before its first). -/
def clockLastMono (l : Option (w64 × Nat)) : w64 :=
  match l with
  | some p => p.1
  | none => clockMinReading

/-- A reading at least the boot's previous one is at least its last monotonic value. -/
theorem clockLastMono_le {l : Option (w64 × Nat)} {mono : w64} {τ' : Nat}
    (h : ∀ m τ, l = some (m, τ) → sint.Z m ≤ sint.Z mono ∧ τ ≤ τ') :
    sint.Z (clockLastMono l) ≤ sint.Z mono := by
  cases l with
  | none => exact clockMinReading_le mono
  | some q => exact (h q.1 q.2 rfl).1

/-- The clock has a reading from every state: the wall clock zero, the boot's previous monotonic
value (zero for its first) at the later of the real time and the previous reading's. -/
theorem clock_step_exists [GooseExts] [GoGlobalContext] (h : GMap Loc (NonAtomic val))
    (s : ClockLocal) (g : ClockGlobal) : ∃ e' h' s' g', ClockStep "now" #() h s g e' h' s' g' := by
  cases hq : s.last with
  | none =>
    refine ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, W64 0, g.now, by decide, by decide, Nat.le_refl _,
      ?_, rfl, rfl, rfl⟩
    intro m τ he; rw [hq] at he; cases he
  | some q =>
    refine ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, q.1, max g.now q.2, by decide, by decide,
      Nat.le_max_left _ _, ?_, rfl, rfl, rfl⟩
    intro m τ he; rw [hq] at he; cases he; exact ⟨Int.le_refl _, Nat.le_max_right _ _⟩

/-! ## The semantics the specs hold over -/

/-- **`S` admits a reading where the clock's semantics does**: its steps are the clock's
(`ClockStep`) or a proof-only stall (the call steps to itself, the heap and the states unchanged),
and it has a reading step from every state. `clock_semantics` is one; `clockSemStall R`
(`Restrict.lean`) is another. -/
class ClockSemOk [S : ExtSemantics clockExt] : Prop where
  step_sub : ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (s : ClockLocal) (g : ClockGlobal) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal) (g' : ClockGlobal),
    S.step tf o v h s g e' h' s' g' →
      ClockStep o v h s g e' h' s' g' ∨
      (e' = ExternalOp clockExtName o (Val v) ∧ h' = h ∧ s' = s ∧ g' = g)
  step_ex : ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (h : GMap Loc (NonAtomic val))
    (s : ClockLocal) (g : ClockGlobal), ∃ e' h' s' g', S.step tf "now" #() h s g e' h' s' g'

instance clock_semantics_ok : @ClockSemOk clock_semantics where
  step_sub _ _ _ _ _ _ _ _ _ hs := .inl hs
  step_ex h s g := clock_step_exists h s g

/-- A whole reading: the wall clock `(sec, nsec)`, the monotonic reading `mono` and its real time. -/
abbrev ClockRead := w64 × w32 × w64 × Nat

/-- A reading's monotonic value and real time, as the machine's state keeps its last one. -/
def ClockRead.key (x : ClockRead) : w64 × Nat := (x.2.2.1, x.2.2.2)

/-- **Every reading of `S` satisfies `R`**: a reading `(sec, nsec, mono, real)` that `S` takes,
returning `(sec, nsec, mono)`, after the boot's previous reading `prev` has
`R prev (sec, nsec, mono, real)`. What a proof over a restricted semantics (`clockSemStall R`) may use
of it. -/
def ClockStepSat (R : Option (w64 × Nat) → ClockRead → Prop) [S : ExtSemantics clockExt] : Prop :=
  ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (h : GMap Loc (NonAtomic val)) (s : ClockLocal)
    (g : ClockGlobal) (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal) (g' : ClockGlobal)
    (sec : w64) (nsec : w32) (mono : w64) (real : Nat),
    S.step tf "now" #() h s g (Val (PairV (PairV #sec #nsec) #mono)) h' s' g' →
      s'.last = some (mono, real) → R s.last (sec, nsec, mono, real)

/-- The previous reading after `l`, from `p0` before the first: the last of `l`, or `p0`. -/
def clockLastKey (p0 : Option (w64 × Nat)) (l : List ClockRead) : Option (w64 × Nat) :=
  match l.getLast? with
  | some x => some x.key
  | none => p0

/-- **`R` along the readings `l`**, from the previous reading `p`: each reading satisfies `R` against
the one before it. -/
def clockChain (R : Option (w64 × Nat) → ClockRead → Prop) : Option (w64 × Nat) → List ClockRead → Prop
  | _, [] => True
  | p, x :: l => R p x ∧ clockChain R (some x.key) l

theorem clockLastKey_append (p0 : Option (w64 × Nat)) (l : List ClockRead) (x : ClockRead) :
    clockLastKey p0 (l ++ [x]) = some x.key := by
  simp [clockLastKey]

theorem clockLastKey_cons (p0 : Option (w64 × Nat)) (x : ClockRead) (l : List ClockRead) :
    clockLastKey p0 (x :: l) = clockLastKey (some x.key) l := by
  cases l with
  | nil => simp [clockLastKey]
  | cons y l =>
    simp only [clockLastKey, List.getLast?_cons_cons]
    cases h : (y :: l).getLast? with
    | none => simp at h
    | some z => rfl

/-- Appending a reading that satisfies `R` against the last extends the chain. -/
theorem clockChain_append (R : Option (w64 × Nat) → ClockRead → Prop) (p : Option (w64 × Nat))
    (l : List ClockRead) (x : ClockRead) :
    clockChain R p (l ++ [x]) ↔ clockChain R p l ∧ R (clockLastKey p l) x := by
  induction l generalizing p with
  | nil => simp [clockChain, clockLastKey]
  | cons y l ih =>
    simp only [List.cons_append, clockChain, ih, clockLastKey_cons]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- A chain holds along every prefix. -/
theorem clockChain_prefix (R : Option (w64 × Nat) → ClockRead → Prop) (p : Option (w64 × Nat))
    {l l' : List ClockRead} (h : l <+: l') (hc : clockChain R p l') : clockChain R p l := by
  obtain ⟨t, rfl⟩ := h
  induction l generalizing p with
  | nil => trivial
  | cons y l ih =>
    simp only [List.cons_append, clockChain] at hc ⊢
    exact ⟨hc.1, ih _ hc.2⟩

/-! ## The ghost state -/

/-- The ghost state of a machine's clock (of one boot): a monotone counter (`name`) following the
last monotonic reading, the boot's readings (`histName`), and the machine's last reading when the
boot's ghost state was allocated (`p0`; `none` in every execution from an initial state or a crash). -/
structure ClockGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName
  histName : GName
  p0 : Option (w64 × Nat)

/-- The shared ghost state of the clocks: a monotone counter following the real time
(`timeName`). -/
structure ClockGlobalGS (GF : BundledGFunctors) where
  allG : AllG GF
  timeName : GName

section ghost
variable {GF : BundledGFunctors}

/-- The interpretation of a machine's clock state `s` (under the clock's semantics `S`): the counter
follows the boot's last monotonic reading, and the ghost list `hist` holds the boot's readings, the
last agreeing with `s.last` (`p0` before the first), with the chain of every restriction `S`
satisfies along them. -/
def clockLocalCtx [S : ExtSemantics clockExt] (hL : ClockGS GF) (s : ClockLocal) : IProp GF :=
  letI := hL.allG
  iprop(monoNatAuthOwn hL.name 1 (clockReadingEnc (clockLastMono s.last)) ∗
    ∃ hist : List ClockRead, monoListAuthOwn hL.histName 1 hist ∗
      ⌜s.last = clockLastKey hL.p0 hist⌝ ∗
      ⌜∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R → clockChain R hL.p0 hist⌝)

/-- The real time is `τ`: the authority over the counter. -/
def realTimeAuth (hG : ClockGlobalGS GF) (τ : Nat) : IProp GF :=
  letI := hG.allG
  monoNatAuthOwn hG.timeName 1 τ

/-- Real time has reached `τ` (persistent). -/
def realTimeLbG (hG : ClockGlobalGS GF) (τ : Nat) : IProp GF :=
  letI := hG.allG
  monoNatLbOwn hG.timeName τ

theorem clock_local_init [S : ExtSemantics clockExt] (hPre : AllG GF) (s : ClockLocal) :
    ⊢@{IProp GF} |==> ∃ hL : ClockGS GF, clockLocalCtx hL s ∗ iprop(True) := by
  letI := hPre
  imod mono_nat_own_alloc (GF := GF) (clockReadingEnc (clockLastMono s.last)) with ⟨%γ, Ha, -⟩
  imod mono_list_own_alloc (GF := GF) ([] : List ClockRead) with ⟨%γh, Hh, -⟩
  imodintro
  iexists (⟨hPre, γ, γh, s.last⟩ : ClockGS GF)
  isplitl [Ha Hh]
  · unfold clockLocalCtx
    iframe Ha
    iexists []
    iframe Hh
    ipureintro
    exact ⟨rfl, fun _ _ => trivial⟩
  · itrivial

theorem clock_global_init (hPre : AllG GF) (g : ClockGlobal) :
    ⊢@{IProp GF} |==> ∃ hG : ClockGlobalGS GF, realTimeAuth hG g.now ∗ iprop(True) := by
  letI := hPre
  imod mono_nat_own_alloc (GF := GF) g.now with ⟨%γ, Ha, -⟩
  imodintro
  iexists (⟨hPre, γ⟩ : ClockGlobalGS GF)
  isplitl [Ha]
  · unfold realTimeAuth
    iexact Ha
  · itrivial

end ghost

/-- The ghost state of the clock (under its semantics `S`): a counter and the readings per machine
and boot, and the real time shared. It makes no assumption on the initial states. -/
instance clock_interp [S : ExtSemantics clockExt] : ExtInterp clockExt where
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

/-- The ghost state makes no assumption on the initial states (of any semantics of the clock). -/
instance clock_init_compat [S : ExtSemantics clockExt] : ExtInitCompat clockExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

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

/-- The machine's last reading when this boot's ghost state was allocated: the previous reading of
the boot's first (`none` in every execution from an initial state or a crash). -/
abbrev machineBootPrev : Option (w64 × Nat) := (gooseClockGS (L := L)).p0

/-- **The boot's readings so far start with `l`** (persistent). -/
def machineHist (l : List ClockRead) : IProp GF :=
  letI := (gooseClockGS (L := L)).allG
  monoListLbOwn (gooseClockGS (L := L)).histName l

/-- **The real time is `τ`**: its authority, which the state interpretation holds and lends to the
update of a reading (`wp_clockNowAU`). -/
def ownRealTime (τ : Nat) : IProp GF := realTimeAuth (gooseClockGlobalGS (G := G)) τ

/-- **Real time has reached `τ`** (persistent). -/
def realTimeLb (τ : Nat) : IProp GF := realTimeLbG (gooseClockGlobalGS (G := G)) τ

instance machineClockLb_persistent (r : w64) : Persistent (machineClockLb (L := L) r) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb; infer_instance

instance machineClockLb_timeless (r : w64) : Timeless (machineClockLb (L := L) r) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb; infer_instance

instance machineHist_persistent (l : List ClockRead) : Persistent (machineHist (L := L) l) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineHist; infer_instance

/-- Two lists of the boot's readings are one a prefix of the other. -/
theorem machineHist_prefix (l l' : List ClockRead) :
    machineHist (L := L) l ∗ machineHist l' ⊢ ⌜l <+: l' ∨ l' <+: l⌝ := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineHist
  iintro ⟨H1, H2⟩
  iapply mono_list_lb_valid _ l l' $$ H1 H2

/-- A prefix of the boot's readings is one. -/
theorem machineHist_le {l l' : List ClockRead} (h : l <+: l') :
    machineHist (L := L) l' ⊢ machineHist l := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineHist
  iintro H
  iapply monoListLbOwn_le l h $$ H

instance realTimeLb_persistent (τ : Nat) : Persistent (realTimeLb (G := G) τ) := by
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

/-- A bound of the real time is below it. -/
theorem realTimeLb_valid (τ τ0 : Nat) :
    ownRealTime (G := G) τ ∗ realTimeLb τ0 ⊢ ⌜τ0 ≤ τ⌝ := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold ownRealTime realTimeLb realTimeAuth realTimeLbG
  iintro ⟨Ha, Hl⟩
  ihave %Hp := monoNatLbOwn_valid _ _ _ _ $$ Ha Hl
  ipureintro
  exact Hp.2

/-- The real time is a bound of itself. -/
theorem ownRealTime_lb (τ : Nat) : ownRealTime (G := G) τ ⊢ realTimeLb τ := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold ownRealTime realTimeLb realTimeAuth realTimeLbG
  iintro Ha
  iapply monoNatLbOwn_get $$ Ha

/-- A bound of the real time is one of every earlier time. -/
theorem realTimeLb_le {τ τ' : Nat} (h : τ' ≤ τ) : realTimeLb (G := G) τ ⊢ realTimeLb τ' := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold realTimeLb realTimeLbG
  iintro H
  iapply monoNatLbOwn_le _ h $$ H

/-- Real time moves forward. -/
theorem ownRealTime_update {τ τ' : Nat} (h : τ ≤ τ') :
    ownRealTime (G := G) τ ⊢ |==> ownRealTime τ' := by
  letI := (gooseClockGlobalGS (G := G)).allG
  unfold ownRealTime realTimeAuth
  iintro Ha
  imod mono_nat_own_update τ' h $$ Ha with ⟨Ha, -⟩
  imodintro
  iexact Ha

theorem clock_local_ctx_eq (σ : ClockLocal) :
    ExtInterp.localCtx (E := clockExt) (extLocalGS clockExt) σ ⊣⊢
      clockLocalCtx (gooseClockGS (L := L)) σ := .rfl

theorem clock_global_ctx_eq (g : ClockGlobal) :
    ExtInterp.globalCtx (E := clockExt) (extGlobalGS clockExt) g ⊣⊢
      ownRealTime (G := G) g.now := .rfl

/-- **A clock reading, logically atomic**: some wall clock `(sec, nsec)`, `nsec` in `[0, 1e9)`, and
a monotonic reading `mono` at least the bound `r` held, at the real time `τ'`. The caller's update
runs at the reading with the real time's authority `ownRealTime τ'`, and learns:
* the boot's previous reading `prev` (`mono` and `τ'` at least its) and `R prev (sec, nsec, mono, τ')`
  for every restriction `R` the semantics satisfies (`ClockStepSat R`);
* the boot's readings before this one, `hist` (`prev` the last of them, or `machineBootPrev` before
  the first), the boot's readings `machineHist (hist ++ [new])` (persistent), and the chain of every
  such `R` along them (`clockChain`, from `machineBootPrev`);
its continuation gets `machineClockLb mono` and `realTimeLb τ'`. Over a semantics with a proof-only
stall (`ClockSemOk`), a stalled call is the same call again (Löb induction). -/
theorem wp_clockNowAU [GoGlobalContext] (r : w64) (Φ : val → IProp GF) :
    machineClockLb (L := L) r -∗
    ▷ (∀ (sec : w64) (nsec : w32) (mono : w64) (τ' : Nat) (prev : Option (w64 × Nat))
        (hist : List ClockRead),
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ -∗ ⌜sint.Z r ≤ sint.Z mono⌝ -∗
      ⌜∀ v τ, prev = some (v, τ) → sint.Z v ≤ sint.Z mono ∧ τ ≤ τ'⌝ -∗
      ⌜∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R →
        R prev (sec, nsec, mono, τ')⌝ -∗
      ⌜prev = clockLastKey (machineBootPrev (L := L)) hist⌝ -∗
      ⌜∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R →
        clockChain R (machineBootPrev (L := L)) (hist ++ [(sec, nsec, mono, τ')])⌝ -∗
      machineHist (L := L) (hist ++ [(sec, nsec, mono, τ')]) -∗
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
  icases Hl with ⟨Hl, %hist, Hh, %Hagree, %Hchain⟩
  have Hle : sint.Z (clockLastMono σ.last) ≤ sint.Z mono := clockLastMono_le Hlast
  have Hstep : ∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R →
      R σ.last (sec, nsec, mono, τ') :=
    fun R hR => hR _ σ g _ _ _ sec nsec mono τ' Hst rfl
  have Hchain' : ∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R →
      clockChain R (gooseClockGS (L := L)).p0 (hist ++ [(sec, nsec, mono, τ')]) := by
    intro R hR
    refine (clockChain_append R _ hist _).mpr ⟨Hchain R hR, ?_⟩
    rw [← Hagree]
    exact Hstep R hR
  -- the counter
  unfold machineClockLb
  ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ Hl Hlb
  imod mono_nat_own_update (clockReadingEnc mono)
    ((clockReadingEnc_le_iff (clockLastMono σ.last) mono).mpr Hle) $$ Hl with ⟨Ha, #Hlb'⟩
  -- the boot's readings
  imod monoListAuthOwn_update_app [(sec, nsec, mono, τ')] $$ Hh with ⟨Hh, #Hhl'⟩
  ihave #Hhist : machineHist (L := L) (hist ++ [(sec, nsec, mono, τ')]) $$ [Hhl']
  · unfold machineHist
    iexact Hhl'
  -- the real time
  imod ownRealTime_update (G := G) Hτg $$ Hg with Hown
  imod HΦ $$ %sec %nsec %mono %τ' %σ.last %hist %(And.intro Hn0 Hn1)
    %(Int.le_trans ((clockReadingEnc_le_iff r _).mp Hv.2) Hle) %Hlast %Hstep %Hagree %Hchain'
    Hhist Hown with ⟨Hown, HΦ⟩
  ihave #Hrt := ownRealTime_lb (G := G) τ' $$ Hown
  imodintro
  iframe Hheap
  isplitl [Ha Hh]
  · iapply (clock_local_ctx_eq (L := L) _).mpr
    unfold clockLocalCtx clockLastMono
    iframe Ha
    iexists hist ++ [(sec, nsec, mono, τ')]
    iframe Hh
    ipureintro
    exact ⟨(clockLastKey_append (gooseClockGS (L := L)).p0 hist (sec, nsec, mono, τ')).symm,
      Hchain'⟩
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
  iintro %sec %nsec %mono %τ' %prev %hist %Hn %Hle - - - - - Hown
  imodintro
  iframe Hown
  iintro #Hlb' -
  iapply HΦ
  iframe Hlb'
  ipureintro
  exact ⟨Hn, Hle⟩

end lifting

/-! ## The bound where the clock's instances are not in scope -/

/-- A program has at most one semantics of an extension: `HasExt E` fixes it (it is the semantics at
`E`'s position in the program's list, which `E`'s name determines). -/
theorem HasExt.sem_unique [GooseExts] [GooseSemantics] [GooseInterp] {E : GooseExt}
    {S₁ S₂ : ExtSemantics E} {I₁ I₂ : ExtInterp E}
    (h₁ : @HasExt _ _ _ E S₁ I₁) (h₂ : @HasExt _ _ _ E S₂ I₂) : S₁ = S₂ :=
  h₁.sem_eq.symm.trans h₂.sem_eq

section any
variable [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors} [L : GooseLocalGS GF]

/-- **This machine's monotonic clock has read at least `r` in this boot**, stated without the clock's
instances: `machineClockLb r` under whichever semantics of the clock the program has (under every
`ExtSemantics clockExt` with `HasExt clockExt`, of which there is at most one, `HasExt.sem_unique`;
vacuous for a program without the clock). For a statement made where the clock's instances are not
in scope, such as a package's invariant (`time`'s `startNano`): `machineClockLbAny_intro` makes it
from `machineClockLb r`, `machineClockLbAny_elim` gives `machineClockLb r` back. -/
def machineClockLbAny (r : w64) : IProp GF :=
  iprop(∀ (_ : ExtSemantics clockExt) (_ : HasExt clockExt), machineClockLb (L := L) r)

instance machineClockLbAny_persistent (r : w64) : Persistent (machineClockLbAny (L := L) r) := by
  unfold machineClockLbAny
  refine @forall_persistent _ _ _ _ _ fun S => ?_
  refine @forall_persistent _ _ _ _ _ fun hX => ?_
  exact @machineClockLb_persistent _ _ _ S hX GF L r

theorem machineClockLbAny_intro [S : ExtSemantics clockExt] [hX : HasExt clockExt]
    (r : w64) : machineClockLb (L := L) r ⊢ machineClockLbAny r := by
  unfold machineClockLbAny
  iintro #H %S' %hX'
  cases HasExt.sem_unique hX' hX
  iexact H

theorem machineClockLbAny_elim [S : ExtSemantics clockExt] [hX : HasExt clockExt]
    (r : w64) : machineClockLbAny (L := L) r ⊢ machineClockLb r := by
  unfold machineClockLbAny
  iintro H
  ispecialize H $$ %S %hX
  iexact H

end any

end Perennial
