/-
Shared definitions of the proofs of `internal/sync`: its `isPkgInit`, and the predicates of its
`Mutex`, `isLock γ m R` (the mutex at `m`, with ghost names `γ`, protects `R`, persistent) and
`ownLock γ m` (it is held).

`Mutex` is Go's `struct { state int32; sema uint32 }`; `Lock` and `Unlock` are Go's, translated,
and `TryLock`, `lockSlow` and `unlockSlow` are the reference implementation
(`goose/model/overlay/internal/sync/mutex.go`): Go's code with its racy reads of `state` arbitrary,
but the one after `runtime_SemacquireMutex`, an atomic load.

The low three bits of `state` are `mutexLocked` (`L`), `mutexWoken` (`W`) and `mutexStarving`
(`S`); the rest counts waiters, which the proof does not track: every write keeps or sets the low
bits independently of the count (`lo` below). `sema` is the runtime semaphore's count (the model
of `runtime_SemacquireMutex` and `runtime_Semrelease`), at most `1`.

The ghost state (`LockNames`):
* `lk`, the lock token (`ownLock`): in the invariant with `R` when the mutex is free (`¬L`, `¬S`);
  with the holder when `L`; in the semaphore's count with `R` when handed off in starvation mode
  (`S`, `¬L`, count `1`); in the invariant while the handoff is in transit (`tr`: the unlocker
  between its `AddInt32` and its `runtime_Semrelease`, and the waiter between taking the count and
  its `AddInt32`), when the transit's owner holds `R` and half of `tr`.
* `wk`, the woken token: in the invariant when `¬W`; with the goroutine that set `W` (a spinning
  `lockSlow`, or an unlocker until it releases the semaphore), or in the semaphore's count
  (`W`, `¬S`, count `1`), or with the waiter that took that count (`awoke` in `lockSlow`).
* `tr`, the transit flag, and `sema`, the semaphore's count (half in each invariant).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.GeneratedProof.internal.sync
public import Perennial.Proof.internal.gomodel.Base
public import Perennial.Proof.internal.race.Base
public import Perennial.Proof.unsafe.Base
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode OFE

namespace internal.sync

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.sync.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.internal.sync :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.internal.sync :=
  build_get_is_pkg_init_wf

end wps

/-! ### The low bits of `state` -/

/-- The low three bits of a `state` value. -/
def lo (v : w32) : Nat := v.toNat % 8

theorem lo_lt (v : w32) : lo v < 8 := Nat.mod_lt _ (by decide)

/-- `mutexLocked`. -/
def bL (v : w32) : Bool := decide (lo v % 2 = 1)
/-- `mutexWoken`. -/
def bW (v : w32) : Bool := decide (lo v / 2 % 2 = 1)
/-- `mutexStarving`. -/
def bS (v : w32) : Bool := decide (4 ≤ lo v)

theorem toNat_W32 (c : Nat) (hc : c < 2 ^ 31) : (W32 (c : Int)).toNat = c := by
  simp only [W32, BitVec.toNat_ofInt]
  omega

theorem nat_and_mod8 (a b : Nat) : (a &&& b) % 8 = (a % 8) &&& (b % 8) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h8 : (8 : Nat) = 2 ^ 3 := rfl
  rw [h8, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < 3 <;> simp [hi]

theorem nat_and_lt8 (a b : Nat) (hb : b < 8) : a &&& b = (a % 8) &&& b := by
  have h1 : a &&& b < 8 := Nat.lt_of_le_of_lt Nat.and_le_right hb
  have h2 : (a &&& b) % 8 = a &&& b := Nat.mod_eq_of_lt h1
  rw [← h2, nat_and_mod8, Nat.mod_eq_of_lt hb]

/-- A test of `state`'s low bits. -/
theorem and_eq_iff (v : w32) (c d : Nat) (hc : c < 8) (hd : d < 8) :
    v &&& W32 c = W32 d ↔ lo v &&& c = d := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, toNat_W32 c (by omega), toNat_W32 d (by omega), lo,
    nat_and_lt8 _ _ hc]

theorem lo_or (v : w32) (c : Nat) (hc : c < 8) : lo (v ||| W32 c) = lo v ||| c := by
  simp only [lo]
  rw [BitVec.toNat_or, toNat_W32 c (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  have h8 : (8 : Nat) = 2 ^ 3 := rfl
  rw [h8, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases hi : i < 3
  · simp [hi]
  · have : c.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (by
        have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this))
    simp [hi, this]

theorem lo_andnot (v : w32) (c : Nat) (hc : c < 8) :
    lo (v &&& ~~~W32 c) = lo v &&& (7 - c) := by
  simp only [lo]
  rw [BitVec.toNat_and, nat_and_mod8, BitVec.toNat_not, toNat_W32 c (by omega)]
  congr 1
  omega

theorem lo_add (v w : w32) : lo (v + w) = (lo v + lo w) % 8 := by
  simp only [lo, BitVec.toNat_add]
  omega

theorem lo_sub (v w : w32) : lo (v - w) = (lo v + (8 - lo w)) % 8 := by
  simp only [lo, BitVec.toNat_sub]
  omega

theorem lo_W32 (c : Nat) (hc : c < 2 ^ 31) : lo (W32 c) = c % 8 := by
  simp only [lo, toNat_W32 c hc]

theorem lo_W32_neg (c : Nat) (hc : c < 2 ^ 31) : lo (W32 (-(c : Int))) = (8 - c % 8) % 8 := by
  simp only [lo, W32, BitVec.toNat_ofInt]
  omega

/-- The bitwise operations the code applies to `state`'s low bits, in a form `omega` uses. -/
theorem r_bits (r : Nat) (hr : r < 8) :
    (r &&& 1 = r % 2) ∧ (r &&& 2 = r / 2 % 2 * 2) ∧ (r &&& 4 = r / 4 * 4) ∧
    (r &&& 3 = r % 4) ∧ (r &&& 5 = r % 2 + r / 4 * 4) ∧ (r &&& 7 = r) ∧
    (r ||| 1 = r - r % 2 + 1) ∧ (r ||| 2 = r + (1 - r / 2 % 2) * 2) ∧
    (r ||| 4 = r % 4 + 4) ∧ (r &&& (7 - 2) = r - r / 2 % 2 * 2) := by
  revert r; decide

/-! The tests and updates of `state` in the code, at its constants. -/

theorem and_eq_iff' (v c d : w32) (hc : c.toNat < 8) :
    v &&& c = d ↔ lo v &&& c.toNat = d.toNat := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, nat_and_lt8 _ _ hc]; rfl

theorem lo_or' (v c : w32) (hc : c.toNat < 8) : lo (v ||| c) = lo v ||| c.toNat := by
  have h := lo_or v c.toNat hc
  have hc' : W32 (c.toNat : Int) = c := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_W32 _ (by omega)]
  rw [hc'] at h; exact h

theorem lo_andnot' (v c : w32) (hc : c.toNat < 8) :
    lo (v &&& ~~~c) = lo v &&& (7 - c.toNat) := by
  have h := lo_andnot v c.toNat hc
  have hc' : W32 (c.toNat : Int) = c := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_W32 _ (by omega)]
  rw [hc'] at h; exact h

theorem test1 (v : w32) : v &&& W32 1 = W32 0 ↔ lo v % 2 = 0 := by
  rw [and_eq_iff' v _ _ (by decide), show (W32 1 : w32).toNat = 1 from rfl,
    show (W32 0 : w32).toNat = 0 from rfl, (r_bits _ (lo_lt v)).1]
theorem test2 (v : w32) : v &&& W32 2 = W32 0 ↔ lo v / 2 % 2 = 0 := by
  rw [and_eq_iff' v _ _ (by decide), show (W32 2 : w32).toNat = 2 from rfl,
    show (W32 0 : w32).toNat = 0 from rfl, (r_bits _ (lo_lt v)).2.1]; omega
theorem test4 (v : w32) : v &&& W32 4 = W32 0 ↔ lo v < 4 := by
  rw [and_eq_iff' v _ _ (by decide), show (W32 4 : w32).toNat = 4 from rfl,
    show (W32 0 : w32).toNat = 0 from rfl, (r_bits _ (lo_lt v)).2.2.1]; have := lo_lt v; omega
theorem test3 (v : w32) : v &&& W32 3 = W32 0 ↔ lo v % 4 = 0 := by
  rw [and_eq_iff' v _ _ (by decide), show (W32 3 : w32).toNat = 3 from rfl,
    show (W32 0 : w32).toNat = 0 from rfl, (r_bits _ (lo_lt v)).2.2.2.1]
theorem test5 (v : w32) : v &&& W32 5 = W32 0 ↔ lo v % 2 = 0 ∧ lo v < 4 := by
  rw [and_eq_iff' v _ _ (by decide), show (W32 5 : w32).toNat = 5 from rfl,
    show (W32 0 : w32).toNat = 0 from rfl, (r_bits _ (lo_lt v)).2.2.2.2.1]
  have := lo_lt v; omega
theorem test5_1 (v : w32) : v &&& W32 5 = W32 1 ↔ lo v % 2 = 1 ∧ lo v < 4 := by
  rw [and_eq_iff' v _ _ (by decide), show (W32 5 : w32).toNat = 5 from rfl,
    show (W32 1 : w32).toNat = 1 from rfl, (r_bits _ (lo_lt v)).2.2.2.2.1]
  have := lo_lt v; omega

theorem lo_or1 (v : w32) : lo (v ||| W32 1) = lo v - lo v % 2 + 1 := by
  rw [lo_or' v _ (by decide), show (W32 1 : w32).toNat = 1 from rfl,
    (r_bits _ (lo_lt v)).2.2.2.2.2.2.1]
theorem lo_or2 (v : w32) : lo (v ||| W32 2) = lo v + (1 - lo v / 2 % 2) * 2 := by
  rw [lo_or' v _ (by decide), show (W32 2 : w32).toNat = 2 from rfl,
    (r_bits _ (lo_lt v)).2.2.2.2.2.2.2.1]
theorem lo_or4 (v : w32) : lo (v ||| W32 4) = lo v % 4 + 4 := by
  rw [lo_or' v _ (by decide), show (W32 4 : w32).toNat = 4 from rfl,
    (r_bits _ (lo_lt v)).2.2.2.2.2.2.2.2.1]
theorem lo_andnot2 (v : w32) : lo (v &&& ~~~W32 2) = lo v - lo v / 2 % 2 * 2 := by
  rw [lo_andnot' v _ (by decide), show (W32 2 : w32).toNat = 2 from rfl,
    (r_bits _ (lo_lt v)).2.2.2.2.2.2.2.2.2]
theorem lo_add8 (v : w32) : lo (v + W32 8) = lo v := by
  rw [lo_add, show lo (W32 8) = 0 by decide]
  have := lo_lt v; omega
theorem lo_sub8 (v : w32) : lo (v - W32 8) = lo v := by
  rw [lo_sub, show lo (W32 8) = 0 by decide]
  have := lo_lt v; omega
theorem lo_addm1 (v : w32) : lo (v + W32 (-1)) = (lo v + 7) % 8 := by
  rw [lo_add, show lo (W32 (-1)) = 7 by decide]
theorem lo_addm7 (v : w32) : lo (v + W32 (-7)) = (lo v + 1) % 8 := by
  rw [lo_add, show lo (W32 (-7)) = 1 by decide]
theorem lo_addm11 (v : w32) : lo (v + (W32 (-7) - W32 4)) = (lo v + 5) % 8 := by
  rw [lo_add, show lo (W32 (-7) - W32 4) = 5 by decide]

theorem bL_eq (v : w32) : bL v = decide (lo v % 2 = 1) := rfl
theorem bW_eq (v : w32) : bW v = decide (lo v / 2 % 2 = 1) := rfl
theorem bS_eq (v : w32) : bS v = decide (4 ≤ lo v) := rfl

/-! ### The ghost state and the invariant -/

/-- The ghost names of a `Mutex`. -/
structure LockNames where
  /-- the lock token -/
  lk : GName
  /-- the woken token -/
  wk : GName
  /-- the handoff's transit flag -/
  tr : GName
  /-- the semaphore's count -/
  sema : GName

/-- The pure facts that relate `state`'s low bits `v`, the semaphore's count `c` and the transit
flag `tr`. -/
def lockWf (v c : w32) (tr : Bool) : Prop :=
  (c = W32 0 ∨ c = W32 1) ∧
  (bS v = true → bW v = false) ∧
  (tr = true → bS v = true ∧ bL v = false ∧ c = W32 0) ∧
  (tr = false → bL v = false → bS v = true → c = W32 1) ∧
  (bS v = true → c = W32 1 → bL v = false) ∧
  (c = W32 1 → bS v = false → bW v = true)

section lock
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.sync.Assumptions]

/-- An exclusive token. -/
abbrev tok (γ : GName) : IProp GF := ghostVar γ 1 ()

theorem tok_excl (γ : GName) : ⊢ tok (GF := GF) γ -∗ tok γ -∗ False := by
  iintro H1 H2
  icases ghostVar_valid_2 γ () 1 () 1 $$ H1 H2 with %Hbad
  exfalso
  have : (1 + 1 : Rat) ≤ 1 := Hbad.1
  grind

/-- The namespace of the semaphore's invariant. -/
abbrev semaN : Namespace := nroot.@"sema"
/-- The namespace of the mutex's invariant. -/
abbrev muN : Namespace := nroot.@"mu"

theorem mask_mu_sema : (↑muN : CoPset) ⊆ ⊤ \ ↑semaN := by
  intro p hp
  rw [LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "mu" ≠ "sema") p ⟨hp, h⟩⟩

/-- The semaphore's invariant: its count, half of `γ.sema`. -/
abbrev semaInv (x : Loc) (γ : GName) : IProp GF :=
  iprop(∃ c : w32, x ↦ c ∗ ghostVar γ (1 : Qp).half c)

/-- The ghost part of the mutex's invariant, for `state`'s value `v`, the semaphore's count `c`
and the transit flag `tr`. -/
def lockGhost (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) : IProp GF :=
  iprop("Htr" ∷ ghostVar γ.tr (1 : Qp).half tr ∗
    "%Hwf" ∷ ⌜lockWf v c tr⌝ ∗
    "Hwk" ∷ (if bW v then iprop(True) else tok γ.wk) ∗
    "Hslot" ∷ (if c = W32 1 ∧ bS v = false then tok γ.wk else iprop(True)) ∗
    "Hlk" ∷ (if tr then tok γ.lk else
      iprop(ghostVar γ.tr (1 : Qp).half false ∗
        (if bL v then iprop(True) else iprop(tok γ.lk ∗ R)))))

/-- The mutex's invariant over its `state` cell `s`. -/
abbrev lockInv (γ : LockNames) (s : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ (v c : w32) (tr : Bool),
    "Hs" ∷ s ↦ v ∗
    "Hc" ∷ ghostVar γ.sema (1 : Qp).half c ∗
    "Hg" ∷ lockGhost γ R v c tr)

theorem lockGhost_ne (γ : LockNames) (v c : w32) (tr : Bool) :
    NonExpansive (fun R => lockGhost (GF := GF) γ R v c tr) where
  ne n R1 R2 h := by
    unfold lockGhost named
    refine BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl ?_)))
    cases tr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine BI.sep_ne.ne .rfl ?_
      cases bL v
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact BI.sep_ne.ne .rfl h
      · simp only [↓reduceIte]; exact .rfl
    · simp only [↓reduceIte]; exact .rfl

/-- `lockGhost` depends on `state` through its low bits only. -/
theorem lockGhost_lo (γ : LockNames) (R : IProp GF) {v v' c : w32} {tr : Bool}
    (h : lo v' = lo v) : lockGhost γ R v' c tr = lockGhost γ R v c tr := by
  unfold lockGhost lockWf bL bW bS; rw [h]

/-- A handoff in transit: the unlocker of a starving mutex, between its `AddInt32` and its
`runtime_Semrelease` (`unlockSlow`'s precondition when `S`). -/
def ownHandoff (γ : LockNames) (R : IProp GF) : IProp GF :=
  iprop(ghostVar γ.tr (1 : Qp).half true ∗ R)

end lock

end internal.sync

section lock
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.sync.Assumptions]

open internal.sync

def isLockDef (γ : LockNames) (m : Loc) (R : IProp GF) : IProp GF :=
  iprop("#Hsinv" ∷ inv semaN (semaInv (structFieldRef internal.sync.Mutex go!"sema" m) γ.sema) ∗
    "#Hinv" ∷ inv muN (lockInv γ (structFieldRef internal.sync.Mutex go!"state" m) R))
/-- The `internal/sync.Mutex` at `m`, with ghost names `γ`, is a lock protecting `R`
(sealed). -/
@[irreducible] def isLock (γ : LockNames) (m : Loc) (R : IProp GF) : IProp GF := isLockDef γ m R
theorem isLock_unseal : @isLock = @isLockDef := by funext; with_unfolding_all rfl

def ownLockDef (γ : LockNames) (_m : Loc) : IProp GF := tok γ.lk
/-- The `internal/sync.Mutex` at `m`, with ghost names `γ`, is locked, by the owner of this
(sealed). -/
@[irreducible] def ownLock (γ : LockNames) (m : Loc) : IProp GF := ownLockDef γ m
theorem ownLock_unseal : @ownLock = @ownLockDef := by funext; with_unfolding_all rfl

theorem ownLock_exclusive (γ : LockNames) (m : Loc) :
    ⊢ ownLock (GF := GF) γ m -∗ ownLock γ m -∗ False := by
  rw [ownLock_unseal]; unfold ownLockDef
  exact tok_excl γ.lk

instance isLock_ne (γ : LockNames) (m : Loc) : NonExpansive (isLock (GF := GF) γ m) where
  ne n R1 R2 h := by
    rw [isLock_unseal]; unfold isLockDef named
    refine BI.sep_ne.ne .rfl ((inv_ne muN).ne ?_)
    unfold lockInv named
    refine exists_ne fun v => exists_ne fun c => exists_ne fun tr => ?_
    exact BI.sep_ne.ne .rfl (BI.sep_ne.ne .rfl ((lockGhost_ne γ v c tr).ne h))

instance isLock_persistent (γ : LockNames) (m : Loc) (R : IProp GF) :
    Persistent (isLock γ m R) := by
  rw [isLock_unseal]; unfold isLockDef named; infer_instance

instance locked_timeless (γ : LockNames) (m : Loc) : Timeless (ownLock (GF := GF) γ m) := by
  rw [ownLock_unseal]; unfold ownLockDef; infer_instance

theorem lockWf_zero : lockWf (W32 0) (W32 0) false := by
  unfold lockWf bL bW bS lo; decide

/-- A zero `Mutex` is an unlocked lock. -/
theorem init_lock (R : IProp GF) (E : CoPset) (m : Loc) :
    ⊢ typedPointsto (GF := GF) m (zero_val internal.sync.Mutex) (DFrac.own 1) -∗ ▷ R ={E}=∗
      ∃ γ, isLock γ m R := by
  iintro Hm HR
  iStructNamed Hm
  rw [show (zero_val internal.sync.Mutex).state' = W32 0 from rfl,
    show (zero_val internal.sync.Mutex).sema' = W32 0 from rfl]
  imod ghostVar_alloc () with ⟨%γlk, Hlk⟩
  imod ghostVar_alloc () with ⟨%γwk, Hwk⟩
  imod ghostVar_alloc false with ⟨%γtr, Htr⟩
  imod ghostVar_alloc (W32 0) with ⟨%γs, Hc⟩
  icases (ghostVar_split_half (GF := GF) γtr 1 false).1 $$ Htr with ⟨Htr1, Htr2⟩
  icases (ghostVar_split_half (GF := GF) γs 1 (W32 0)).1 $$ Hc with ⟨Hc1, Hc2⟩
  imod inv_alloc semaN E (semaInv (structFieldRef internal.sync.Mutex go!"sema" m) γs) $$ [sema Hc1] with #Hsinv
  · inext; iexists (W32 0); iframe
  imod inv_alloc muN E (lockInv ⟨γlk, γwk, γtr, γs⟩ (structFieldRef internal.sync.Mutex go!"state" m) R) $$ [state Hc2 Htr1 Htr2 Hlk Hwk HR] with #Hinv
  · inext
    iexists (W32 0), (W32 0), false
    have hW : bW (W32 0) = false := by decide
    have hL : bL (W32 0) = false := by decide
    have hS : bS (W32 0) = false := by decide
    have h01 : ¬ ((W32 0 : w32) = W32 1) := by decide
    unfold lockGhost
    simp only [hW, hL, hS, h01, Bool.false_eq_true, ↓reduceIte, _root_.false_and]
    isplitl [state]
    · iexact state
    isplitl [Hc2]
    · iexact Hc2
    isplitl [Htr1]
    · iexact Htr1
    isplitr
    · ipureintro; exact lockWf_zero
    isplitl [Hwk]
    · iexact Hwk
    isplitr
    · itrivial
    unfold tok named
    iframe
  imodintro
  iexists ⟨γlk, γwk, γtr, γs⟩
  rw [isLock_unseal]; unfold isLockDef
  iframe # ∗

theorem lockWf_locked : lockWf (W32 1) (W32 0) false := by
  unfold lockWf bL bW bS lo; decide

/-- A locked `Mutex` (`state` at `mutexLocked`, no waiter) its owner holds whole becomes a lock
with any invariant `R`, held: `R` is first due at the `Unlock`. -/
theorem init_lock_locked (R : IProp GF) (E : CoPset) (m : Loc) :
    ⊢ typedPointsto (GF := GF) (structFieldRef internal.sync.Mutex go!"state" m) (W32 1)
        (DFrac.own 1) -∗
      typedPointsto (GF := GF) (structFieldRef internal.sync.Mutex go!"sema" m) (W32 0)
        (DFrac.own 1) ={E}=∗
      ∃ γ, isLock γ m R ∗ ownLock γ m := by
  iintro Hs Hsema
  imod ghostVar_alloc () with ⟨%γlk, Hlk⟩
  imod ghostVar_alloc () with ⟨%γwk, Hwk⟩
  imod ghostVar_alloc false with ⟨%γtr, Htr⟩
  imod ghostVar_alloc (W32 0) with ⟨%γs, Hc⟩
  icases (ghostVar_split_half (GF := GF) γtr 1 false).1 $$ Htr with ⟨Htr1, Htr2⟩
  icases (ghostVar_split_half (GF := GF) γs 1 (W32 0)).1 $$ Hc with ⟨Hc1, Hc2⟩
  imod inv_alloc semaN E (semaInv (structFieldRef internal.sync.Mutex go!"sema" m) γs)
    $$ [Hsema Hc1] with #Hsinv
  · inext; iexists (W32 0); iframe
  imod inv_alloc muN E (lockInv ⟨γlk, γwk, γtr, γs⟩
    (structFieldRef internal.sync.Mutex go!"state" m) R) $$ [Hs Hc2 Htr1 Htr2 Hwk] with #Hinv
  · inext
    iexists (W32 1), (W32 0), false
    have hW : bW (W32 1) = false := by decide
    have hL : bL (W32 1) = true := by decide
    have hS : bS (W32 1) = false := by decide
    have h01 : ¬ ((W32 0 : w32) = W32 1) := by decide
    unfold lockGhost
    simp only [hW, hL, hS, h01, Bool.false_eq_true, ↓reduceIte, _root_.false_and]
    isplitl [Hs]
    · iexact Hs
    isplitl [Hc2]
    · iexact Hc2
    isplitl [Htr1]
    · iexact Htr1
    isplitr
    · ipureintro; exact lockWf_locked
    isplitl [Hwk]
    · iexact Hwk
    isplitr
    · itrivial
    unfold named
    iframe
  imodintro
  iexists ⟨γlk, γwk, γtr, γs⟩
  rw [isLock_unseal, ownLock_unseal]; unfold isLockDef ownLockDef
  iframe # ∗

end lock

end Perennial
