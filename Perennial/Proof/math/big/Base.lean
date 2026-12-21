/-
Shared definitions of the proofs of `math/big`: its `isPkgInit`, the value of a magnitude
(`natValue`, `natNormalized`) and `ownInt`.

`ownInt p z` owns the `big.Int` at `p` and says it holds `z`. An `Int` is a sign
`neg` and a magnitude `abs`, a little-endian slice of 64-bit words. The
magnitude is normalized, as Go keeps it: no most significant zero word
(`natNormalized`), so a value has one representation (`crypto/rand.Int`'s model relies
on it: `0 < z < 2^63` is a one-word magnitude).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Code.math.big
public import Perennial.GeneratedProof.math.big
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.sync.PoolDefs
public import Perennial.Proof.slices.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.math.rand.Base
public import Perennial.Proof.math.bits.Base
public import Perennial.Proof.math.Base
public import Perennial.Proof.internal.byteorder.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace math.big

/-- The value of a little-endian list of 64-bit words. -/
def natValue : List w64 → Int
  | [] => 0
  | w :: ws => uint.Z w + 2 ^ 64 * natValue ws

theorem natValue_nonneg : ∀ ws : List w64, 0 ≤ natValue ws
  | [] => by unfold natValue; omega
  | w :: ws => by
    have := natValue_nonneg ws
    unfold natValue; have : 0 ≤ uint.Z w := by word
    omega

/-- A magnitude below `2^64` is its low word. -/
theorem natValue_small (ws : List w64) (h : natValue ws < 2 ^ 64) :
    natValue ws = uint.Z (ws.headD (W64 0)) := by
  cases ws with
  | nil => simp [natValue]; rfl
  | cons w ws =>
    have := natValue_nonneg ws
    have : 0 ≤ uint.Z w := by word
    simp only [natValue, List.headD] at h ⊢
    have : natValue ws = 0 := by omega
    omega

/-- No most significant zero word: how Go keeps a magnitude (`nat.norm`). -/
def natNormalized (ws : List w64) : Prop := ws.getLast? ≠ some (W64 0)

/-- A normalized magnitude with a word is positive. -/
theorem natValue_pos : ∀ ws : List w64, ws ≠ [] → natNormalized ws → 0 < natValue ws
  | [], h, _ => absurd rfl h
  | [w], _, hn => by
    simp only [natNormalized, List.getLast?_singleton, ne_eq, Option.some.injEq] at hn
    have : uint.Z w ≠ 0 := fun h => hn (by word)
    have : 0 ≤ uint.Z w := by word
    simp only [natValue]; omega
  | w :: w' :: ws, _, hn => by
    have ih := natValue_pos (w' :: ws) (List.cons_ne_nil _ _)
      (by simpa [natNormalized, List.getLast?_cons_cons] using hn)
    have : 0 ≤ uint.Z w := by word
    simp only [natValue] at ih ⊢; omega

/-- A normalized magnitude below `2^64` with a word is that one word. -/
theorem natValue_one_word (ws : List w64) (hne : ws ≠ []) (hn : natNormalized ws)
    (h : natValue ws < 2 ^ 64) : ∃ w, ws = [w] := by
  rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩
  · exact absurd rfl hne
  · exact ⟨w, rfl⟩
  · have hpos := natValue_pos (w' :: ws) (List.cons_ne_nil _ _)
      (by simpa [natNormalized, List.getLast?_cons_cons] using hn)
    have : 0 ≤ uint.Z w := by word
    simp only [natValue] at h hpos; omega

/-- The one-word length test is exact for normalized magnitudes. -/
theorem natValue_lt_word (ws : List w64) (hn : natNormalized ws) :
    natValue ws < 2 ^ 64 ↔ ws.length ≤ 1 := by
  constructor
  · intro h
    by_cases he : ws = []
    · simp [he]
    obtain ⟨w, rfl⟩ := natValue_one_word ws he hn h
    simp
  · rcases ws with _ | ⟨w, _ | ⟨v, ws⟩⟩
    · simp [natValue]
    · simp only [natValue, Int.mul_zero, Int.add_zero]
      intro _
      word
    · simp

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- The scratch stack owns its active words and the unused capacity. -/
def ownStack (p : Loc) (n : w64) : IProp GF :=
  iprop(∃ (s : stack) (ws : List w64), p ↦ s ∗ s.w' ↦* ws ∗
    ownSliceCap w64 s.w' (DFrac.own 1) ∗ ⌜s.w'.len = n⌝)

/-- Only empty stacks can be returned to the shared pool. -/
def stackElem (x : GoAny) : IProp GF :=
  iprop(∃ l : Loc, ⌜x = interface.mkOk (go.GoType.PointerType stack.ty) #l⌝ ∗ ownStack l (W64 0))

abbrev stackPoolInv : IProp GF :=
  sync.isPool (globalAddr stackPool) func.nil iprop(True) stackElem

abbrev oneWord : IProp GF :=
  iprop(∃ s : GoSlice, globalAddr natOne ↦□ s ∗ s ↦*□ [W64 1])

/-- The initializer constructs intOne with the shared natOne backing array. -/
abbrev oneConstants : IProp GF :=
  iprop(∃ (s : GoSlice) (p : Loc), globalAddr natOne ↦□ s ∗ s ↦*□ [W64 1] ∗
    globalAddr intOne ↦□ p ∗ p ↦□ Int'.mk false s)

/-- Algorithm cutoffs installed by the Go package initializer. -/
abbrev thresholds : IProp GF :=
  iprop(globalAddr basicSqrThreshold ↦□ W64 12 ∗ globalAddr karatsubaThreshold ↦□ W64 40 ∗
    globalAddr karatsubaSqrThreshold ↦□ W64 80 ∗ globalAddr divRecursiveThreshold ↦□ W64 40)

abbrev arithmeticInit : IProp GF :=
  iprop(oneConstants ∗ stackPoolInv ∗ thresholds)

structure DivisorEntry (b i : Nat) (d : divisor) (ws : List w64) : Prop where
  positive : ws ≠ []
  normal : natNormalized ws
  first : i = 0 → ws.length ≤ 8
  digits : 0 < sint.Z d.ndigits'
  power : (natValue ws).toNat = b ^ d.ndigits'.toNat
  bits : sint.Z d.nbits' = ((natValue ws).toNat.log2 : Int) + 1

def conversionTable (t : GoSlice) (b : Nat) (ds : List divisor) : IProp GF :=
  iprop(t ↦*□ ds ∗ □ ∀ (i : Nat) (d : divisor), ⌜ds[i]? = some d⌝ -∗
    ∃ ws : List w64, d.bbb' ↦*□ ws ∗ ownSliceCap w64 d.bbb' DFrac.discard ∗ ⌜DivisorEntry b i d ws⌝)

instance (t : GoSlice) (b : Nat) (ds : List divisor) :
    Persistent (conversionTable (GF := GF) t b ds) := by
  unfold conversionTable; infer_instance

abbrev decimalTable : GoSlice :=
  slice.mk (structFieldRef «struct#e2440350» go!"table" (globalAddr cacheBase10)) (W64 64) (W64 64)

/-- Published entries are immutable. Only the uninitialized suffix needs exclusive access. -/
def decimalCache : IProp GF :=
  iprop(∃ ds : List divisor, ⌜ds.length ≤ 64⌝ ∗
    conversionTable (slice.slice (decimalTable (sem := sem)) divisor (W64 0) (W64 ds.length)) 10 ds ∗
    slice.slice (decimalTable (sem := sem)) divisor (W64 ds.length) (W64 64) ↦*
      List.replicate (64-ds.length) (zero_val divisor))

abbrev decimalMutex : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef «struct#e2440350» go!"Mutex" (globalAddr cacheBase10))
    decimalCache)

/-- Constants and shared state for primality tests, scanning and formatting. -/
abbrev conversionInit : IProp GF :=
  iprop(∃ (two : GoSlice) (digits sep : GoInterfaceOk),
    globalAddr natTwo ↦□ two ∗ two ↦*□ [W64 2] ∗
    globalAddr errNoDigits ↦□ interface.ok digits ∗ globalAddr errInvalSep ↦□ interface.ok sep ∗
    ⌜errors.IsPointerError digits ∧ errors.IsPointerError sep⌝ ∗ globalAddr leafSize ↦□ W64 8 ∗ decimalMutex)

abbrev isInit : IProp GF := iprop(arithmeticInit ∗ conversionInit)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.math.big :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.math.big :=
  build_get_is_pkg_init_wf

omit package_sem in
theorem all_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.math.big ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.math.big

omit package_sem in
theorem big_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.math.big ⊢ arithmeticInit (GF := GF) := by
  iintro H
  icases all_of_init $$ H with ⟨H,-⟩
  iexact H

omit package_sem in
theorem natOne_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.math.big ⊢ oneWord (GF := GF) := by
  iintro H
  icases big_of_init $$ H with ⟨⟨%s, %p, Hone, Hwords, -⟩, -⟩
  iexists s
  iframe

/-- A share of the header, magnitude and spare capacity. Mutation needs the default full share. -/
def ownInt (p : Loc) (z : Int) (dq : DFrac := .own 1) : IProp GF :=
  iprop(∃ (x : Int') (ws : List w64),
    p ↦{dq} x ∗ x.abs' ↦*{dq} ws ∗ ownSliceCap w64 x.abs' dq ∗
    ⌜(z = if x.neg' then - natValue ws else natValue ws) ∧ natNormalized ws ∧ (ws = [] → x.neg' = false)⌝)

end wps

end math.big

end Perennial
