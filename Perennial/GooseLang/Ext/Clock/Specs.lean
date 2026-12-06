/-
Iris reasoning principles for the clock extension (`clockExt`, `Impl.lean`).

* The ghost state of a machine's clock is a monotone counter that follows the latest monotonic
  reading of the boot (`clockLocalCtx`, through `clockReadingEnc`: a signed reading `x` is the
  counter value `x + 2^63`). A crash allocates a fresh counter for the new boot (`CrashInterp.lean`).
* `machineClockLb r`: **this machine's monotonic clock has read at least `r` in this boot**
  (signed; persistent). `machineClockLb_min` gives one for every boot (`clockMinReading`, below
  every reading), and `machineClockLb_le` weakens one.
* `wp_clockNow`: a reading returns some wall clock `(sec, nsec)` (`nsec` in `[0, 1e9)`) and a
  monotonic reading `mono` at least every bound held, with the bound `machineClockLb mono`.
* The global log has no ghost state: no spec speaks of it (it is for assumptions about executions,
  `clockLog`).
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.GooseLang.Ext.Clock.Impl
public import Perennial.Golang.Theory.PostLifting
public import Perennial.Ghost.MonoNat

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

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

/-- The ghost state of a machine's clock: a monotone counter (its name). -/
structure ClockGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

section ghost
variable {GF : BundledGFunctors}

/-- The interpretation of a machine's clock state `s`: the counter follows its latest monotonic
reading of the boot. -/
def clockLocalCtx (hL : ClockGS GF) (s : ClockLocal) : IProp GF :=
  letI := hL.allG
  monoNatAuthOwn hL.name 1 (clockReadingEnc s.last)

theorem clock_local_init (hPre : AllG GF) (s : ClockLocal) :
    ⊢@{IProp GF} |==> ∃ hL : ClockGS GF, clockLocalCtx hL s ∗ iprop(True) := by
  letI := hPre
  imod mono_nat_own_alloc (GF := GF) (clockReadingEnc s.last) with ⟨%γ, Ha, -⟩
  imodintro
  iexists (⟨hPre, γ⟩ : ClockGS GF)
  isplitl [Ha]
  · unfold clockLocalCtx; iexact Ha
  · itrivial

end ghost

/-- The ghost state of the clock: a counter per machine, none shared (the log has no ghost state).
It makes no assumption on the initial states. -/
instance clock_interp : ExtInterp clockExt where
  LocalGS := ClockGS
  GlobalGS _ := Unit
  localCtx := clockLocalCtx
  globalCtx _ _ := iprop(True)
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart _ _ := iprop(True)
  localStart _ _ := iprop(True)
  global_init _ _ _ _ := by
    iapply bupd_intro; iexists (); isplitl [] <;> itrivial
  local_init GF hPre s _ _ := clock_local_init hPre s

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

/-- **This machine's monotonic clock has read at least `r` in this boot** (signed; persistent). -/
def machineClockLb (r : w64) : IProp GF :=
  letI := (gooseClockGS (L := L)).allG
  monoNatLbOwn (gooseClockGS (L := L)).name (clockReadingEnc r)

instance machineClockLb_persistent (r : w64) : Persistent (machineClockLb (L := L) r) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb; infer_instance

instance machineClockLb_timeless (r : w64) : Timeless (machineClockLb (L := L) r) := by
  letI := (gooseClockGS (L := L)).allG
  unfold machineClockLb; infer_instance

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

theorem clock_local_ctx_eq (σ : ClockLocal) :
    ExtInterp.localCtx (E := clockExt) (extLocalGS clockExt) σ ⊣⊢
      clockLocalCtx (gooseClockGS (L := L)) σ := .rfl

/-- **A clock reading**: some wall clock `(sec, nsec)`, `nsec` in `[0, 1e9)`, and a monotonic reading `mono` at least the
bound `r` held, with the new bound `mono`. -/
theorem wp_clockNow [GoGlobalContext] (r : w64) :
    {{ machineClockLb (L := L) r }} (ExternalOp clockExtName "now" (Val #())) @ s; E
    {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
      machineClockLb mono }} := by
  iintro %Φ #Hlb HΦ
  iapply wp_extStep (X := clockExt) "now" #() Φ (GoGlobalContext.intoVal_not_panic _)
  iintro %h %σ %g Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, σ.last, by decide, by decide, Int.le_refl _, rfl, rfl, rfl⟩
  inext
  iintro %e' %h' %σ' %g' %Hst _
  obtain ⟨rfl, -, sec, nsec, mono, Hn0, Hn1, Hle, rfl, rfl, rfl⟩ := Hst
  imod Hclose
  icases (clock_local_ctx_eq (L := L) σ).mp $$ Hl with Ha
  letI := (gooseClockGS (L := L)).allG
  unfold clockLocalCtx
  unfold machineClockLb
  ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ Ha Hlb
  have Hprev := Hv.2
  imod mono_nat_own_update (clockReadingEnc mono)
    ((clockReadingEnc_le_iff σ.last mono).mpr Hle) $$ Ha with ⟨Ha, #Hlb'⟩
  imodintro
  iframe Hheap Hg
  isplitl [Ha]
  · iapply (clock_local_ctx_eq (L := L) _).mpr
    unfold clockLocalCtx
    iexact Ha
  iapply wp_value'
  iapply HΦ
  iframe Hlb'
  isplitr
  · ipureintro; exact ⟨Hn0, Hn1⟩
  ipureintro
  exact Int.le_trans ((clockReadingEnc_le_iff r σ.last).mp Hprev) Hle

end lifting

end Perennial
