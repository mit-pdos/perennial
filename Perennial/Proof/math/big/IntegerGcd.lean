/- Int.GCD handles either zero input before entering Lehmer's algorithm. -/
module

public import Perennial.Proof.math.big.LehmerGcd
public import Perennial.Spec.math.big.Int__SetUint64

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem gcd_header (p : Loc) (x : Int) (dq : DFrac := .own 1) :
    (ownInt p x dq : IProp GF) ⊢ ∃ e : Int', p ↦{dq} e ∗ (p ↦{dq} e -∗ ownInt p x dq) ∗
      ⌜e.abs'.len = W64 0 ↔ x = 0⌝ ∗ ⌜e.neg' = decide (x < 0)⌝ := by
  unfold ownInt
  iintro ⟨%e, %ws, Hp, Hw, Hc, %hx⟩
  ihave %hw := ownSlice_len $$ Hw
  iexists e
  iframe Hp
  isplitl
  · iintro Hp
    iexists e, ws
    iframe
    ipureintro; exact hx
  have hv := hx.1
  by_cases hz : ws = []
  · subst ws
    have hs := hx.2.2 rfl
    have he : x = 0 := by simpa [hs, natValue] using hv
    simp only [List.length_nil] at hw
    have hl : e.abs'.len = W64 0 := by word
    isplitr <;> ipureintro <;> simp [he, hs, hl]
  have hp := natValue_pos ws hz hx.2.1
  have hn : e.abs'.len ≠ W64 0 := by
    intro h
    rw [h] at hw
    exact hz (List.eq_nil_of_length_eq_zero hw.1)
  isplitr
  · ipureintro; constructor
    · exact fun h => absurd h hn
    intro h; split at hv <;> omega
  ipureintro
  split at hv
  · rw [decide_eq_true (by omega)]; assumption
  rw [decide_eq_false (by omega)]
  exact Bool.eq_false_iff.mpr (by assumption)

theorem argument.header (source : SliceArg) (p : Loc) (x : Int) (dq : DFrac := .own 1) :
    argument (GF := GF) source p x dq ⊢ ∃ e : Int', p ↦{dq} e ∗ (p ↦{dq} e -∗ argument source p x dq) ∗
      ⌜e.abs'.len = W64 0 ↔ x = 0⌝ ∗ ⌜e.neg' = decide (x < 0)⌝ := by
  rcases source with _ | ⟨s, ws⟩
  · simp only [argument]; exact gcd_header p x dq
  simp only [argument]
  iintro ⟨Hp, Hw, Hc, %hx⟩
  ihave %hw := ownSlice_len $$ Hw
  have hs : s.len ≠ 0#64 := by
    intro he
    have h : ws = [] := List.eq_nil_of_length_eq_zero (by word)
    rw [h, natValue] at hx; omega
  iexists Int'.mk false s; iframe Hp
  isplitl
  · iintro Hp; iframe; ipureintro; exact hx
  isplitr <;> ipureintro <;> simp [hs, show x ≠ 0 by omega, show ¬ x < 0 by omega]

variable [package_sem : math.big.Assumptions]

abbrev integerGcdFor (P : Int → Prop) (da : DFrac := .own 1) (db : DFrac := .own 1) : Prop :=
  ∀ (source : SliceArg)
    (p x y l m : Loc) (z0 x0 y0 a0 b0 : Int),
    (y ≠ null → source = none) → (a0 = 0 ∨ b0 = 0 → source = none) → P b0.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z0 ∗ optionalInt x x0 ∗
        optionalInt y y0 ∗ argument source l a0 da ∗ ownInt m b0 db }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"GCD"))
        (Val #x)) (Val #y)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (Int.gcd a0 b0) ∗ argument source l a0 da ∗ ownInt m b0 db ∗
        ∃ u v : Int, (if x = null then iprop(True) else
          if a0 < 0 then signedInt x u else ownInt x u) ∗ optionalInt y v ∗
          ⌜a0*u + b0*v = ↑(Int.gcd a0 b0) ∧
            (b0 ≠ 0 → -(b0.natAbs : Int) ≤ u ∧ u ≤ ↑b0.natAbs) ∧
            (b0.natAbs = 1 → u = 0) ∧
            (a0 = 0 ∨ b0 = 0 → u = a0.sign ∧ v = b0.sign)⌝ }}

theorem wp_integerSharesFor {P : Int → Prop} (da db : DFrac)
    (lehmer : lehmerGcdFor (GF := GF) (hG := hG) P da db)
    (setA : Int.Set.fracSpec (GF := GF) (hG := hG) da)
    (setB : Int.Set.fracSpec (GF := GF) (hG := hG) db)
    (setU : math.big.Int.SetUint64.spec (GF := GF) (hG := hG)) :
    integerGcdFor (GF := GF) (hG := hG) P da db :=
    fun source p x y l m z0 x0 y0 a0 b0 fy fz size => by
  wp_start as ⟨Hp, Hx, Hy, Hl, Hm⟩
  ihave %pl := argument.ne source p l _ _ da $$ [$Hp $Hl]
  ihave %pm := ownInt_ne_frac p m _ _ db $$ [$Hp $Hm]
  icases argument.header source l a0 da $$ Hl with ⟨%ea, Hl, Hla, %za, %na⟩
  icases gcd_header m b0 db $$ Hm with ⟨%eb, Hm, Hmb, %zb, %nb⟩
  icases readIntHeader _ _ _ $$ Hl with ⟨Hln, Hla', Hlc⟩
  icases readIntHeader _ _ _ $$ Hm with ⟨Hmn, Hma, Hmc⟩
  wp_auto
  wp_bind (If (Val _) _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (a0 = 0 ∨ b0 = 0))⌝ ∗
    b_ptr ↦ m ∗ m.[Int', go!"abs"] ↦{db} eb.abs'))) $$ [b Hma]
  · wp_if_destruct <;> iframe <;> ipureintro
    · rw [decide_eq_true (Or.inl (za.mp Hif))]
    simp only [zb, mt za.mpr Hif, false_or]
  iintro %ret ⟨%hr, b, Hma⟩
  subst ret
  wp_auto
  wp_if_destruct
  · ihave Hl := Hlc $$ Hln Hla'
    ihave Hm := Hmc $$ Hmn Hma
    ihave Hl := Hla $$ Hl
    simp only [fz Hif, argument]
    ihave Hm := Hmb $$ Hm
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ p ∗
      ownInt l a0 da ∗ ownInt m b0 db ∗ ∃ j : Int, ownInt p j ∗ ⌜j.natAbs = Int.gcd a0 b0⌝)))
      $$ [a b z Hp Hl Hm]
    · wp_if_destruct
      · have call := setB p m z0 b0
        simp only [pm, ↓reduceIte] at call
        wp_apply call $$ [$Hm $Hp] as ⟨Hp, Hm⟩
        iframe
        isplitr
        · ipureintro; rfl
        ipureintro; simp [za.mp Hif]
      have hb : b0 = 0 := by grind
      have call := setA p l z0 a0
      simp only [pl, ↓reduceIte] at call
      wp_apply call $$ [$Hl $Hp] as ⟨Hp, Hl⟩
      iframe
      isplitr
      · ipureintro; rfl
      ipureintro; simp [hb]
    iintro %ret ⟨%hr, z, Hl, Hm, %j, Hp, %hj⟩
    subst ret
    iunfold ownInt at Hp
    icases Hp with ⟨%e, %ws, Hp, Hw, Hc, %he⟩
    wp_auto
    ihave Hp : ownInt p (Int.gcd a0 b0) $$ [Hp Hw Hc]
    · unfold ownInt
      iexists _, ws
      iframe
      ipureintro
      refine ⟨?_, he.2.1, fun _ => rfl⟩
      have := natValue_nonneg ws
      have hv := he.1
      simp only [Bool.false_eq_true, ↓reduceIte]
      split at hv <;> omega
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ optionalInt x a0.sign)))
      $$ [x lenA negA Hx]
    · wp_if_destruct
      · simp only [optionalInt, ↓reduceIte]
        isplitr <;> ipureintro <;> trivial
      simp only [optionalInt, Hif, ↓reduceIte]
      wp_if_destruct
      · wp_apply setU x x0 (W64 0) $$ Hx as Hx
        rw [za.mp Hif, Int.sign_zero]
        iframe
        ipureintro; rfl
      have hn := mt za.mpr Hif
      wp_apply setU x x0 (W64 1) $$ Hx as Hx
      unfold ownInt
      icases Hx with ⟨%o, %vs, Hx, Hv, Hvc, %ho⟩
      wp_auto
      isplitr
      · ipureintro; rfl
      iexists _, vs
      iframe
      ipureintro
      have hv : natValue vs = 1 := by
        have := natValue_nonneg vs
        have hv := ho.1
        rw [show uint.Z (W64 1) = 1 from rfl] at hv
        split at hv <;> omega
      refine ⟨?_, ho.2.1, ?_⟩
      · simp only [na, hv, decide_eq_true_eq]
        split
        · exact Int.sign_eq_neg_one_of_neg (by omega)
        exact Int.sign_eq_one_of_pos (by omega)
      · intro hz; simp [hz, natValue] at hv
    iintro %ret ⟨%hr, Hx⟩
    subst ret
    wp_auto
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ optionalInt y b0.sign)))
      $$ [y lenB negB Hy]
    · wp_if_destruct
      · simp only [optionalInt, ↓reduceIte]
        isplitr <;> ipureintro <;> trivial
      simp only [optionalInt, Hif, ↓reduceIte]
      wp_if_destruct
      · wp_apply setU y y0 (W64 0) $$ Hy as Hy
        rw [zb.mp Hif, Int.sign_zero]
        iframe
        ipureintro; rfl
      have hn := mt zb.mpr Hif
      wp_apply setU y y0 (W64 1) $$ Hy as Hy
      unfold ownInt
      icases Hy with ⟨%o, %vs, Hy, Hv, Hvc, %ho⟩
      wp_auto
      isplitr
      · ipureintro; rfl
      iexists _, vs
      iframe
      ipureintro
      have hv : natValue vs = 1 := by
        have := natValue_nonneg vs
        have hv := ho.1
        rw [show uint.Z (W64 1) = 1 from rfl] at hv
        split at hv <;> omega
      refine ⟨?_, ho.2.1, ?_⟩
      · simp only [nb, hv, decide_eq_true_eq]
        split
        · exact Int.sign_eq_neg_one_of_neg (by omega)
        exact Int.sign_eq_one_of_pos (by omega)
      · intro hz; simp [hz, natValue] at hv
    iintro %ret ⟨%hr, Hy⟩
    subst ret
    wp_auto
    iapply HΦ
    iframe Hp Hl Hm
    iexists a0.sign, b0.sign
    iframe Hy
    isplitl
    · unfold optionalInt
      by_cases hn : x = null
      · simp only [hn, ↓reduceIte]
        ipureintro; trivial
      simp only [hn, ↓reduceIte]
      split
      · iapply signed_of_own $$ Hx
      iframe
    ipureintro
    rcases Hif with h | h
    · subst a0
      simp
    subst b0
    simp
  ihave Hl := Hlc $$ Hln Hla'
  ihave Hm := Hmc $$ Hmn Hma
  ihave Hl := Hla $$ Hl
  ihave Hm := Hmb $$ Hm
  wp_apply lehmer source
    p x y l m z0 x0 y0 a0 b0 (by grind) (by grind) fy size $$ [$Hp $Hx $Hy $Hl $Hm] as
    ⟨Hp, Hl, Hm, %u, %v, Hx, Hy, %he, %lo, %hi, %unit⟩
  iapply HΦ
  iframe Hp Hl Hm
  iexists u, v
  iframe
  ipureintro; exact ⟨he, fun _ => ⟨lo, hi⟩, unit, fun hz => absurd hz Hif⟩

theorem wp_integerGCDFor {P : Int → Prop}
    (lehmer : lehmerGcdFor (GF := GF) (hG := hG) P)
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (setU : math.big.Int.SetUint64.spec (GF := GF) (hG := hG)) :
    integerGcdFor (GF := GF) (hG := hG) P := by
  apply wp_integerSharesFor (.own 1) (.own 1) lehmer _ _ setU
  all_goals simpa [Int.Set.fracSpec, Int.Set.spec] using set

theorem wp_integerGCD
    (mul : signedMul (GF := GF) (hG := hG))
    (qr : signedQuoRem (GF := GF) (hG := hG))
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (abs : math.big.Int.Abs.spec (GF := GF) (hG := hG))
    (setU : math.big.Int.SetUint64.spec (GF := GF) (hG := hG))
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (mulW_spec : mulW.spec (GF := GF) (hG := hG))
    (sim : lehmerSimulate.spec (GF := GF) (hG := hG))
    (update : lehmerUpdate.spec (GF := GF) (hG := hG))
    (step : euclideanStep (GF := GF) (hG := hG))
    (copyNat : nat.set.spec (GF := GF) (hG := hG)) (source : SliceArg)
    (p x y l m : Loc) (z0 x0 y0 a0 b0 : Int)
    (fy : y ≠ null → source = none) (fz : a0 = 0 ∨ b0 = 0 → source = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z0 ∗ optionalInt x x0 ∗
        optionalInt y y0 ∗ argument source l a0 ∗ ownInt m b0 }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"GCD"))
        (Val #x)) (Val #y)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (Int.gcd a0 b0) ∗ argument source l a0 ∗ ownInt m b0 ∗
        ∃ u v : Int, (if x = null then iprop(True) else
          if a0 < 0 then signedInt x u else ownInt x u) ∗ optionalInt y v ∗
          ⌜a0*u + b0*v = ↑(Int.gcd a0 b0) ∧
            (b0 ≠ 0 → -(b0.natAbs : Int) ≤ u ∧ u ≤ ↑b0.natAbs) ∧
            (b0.natAbs = 1 → u = 0) ∧
            (a0 = 0 ∨ b0 = 0 → u = a0.sign ∧ v = b0.sign)⌝ }} :=
  wp_integerGCDFor (P := fun _ => True)
    (fun src p x y l m z u v a b ha hb fy _ =>
      wp_lehmerGCD mul qr set abs set64 cmp add sub mulW_spec sim update step copyNat
        src p x y l m z u v a b ha hb fy)
    set setU source p x y l m z0 x0 y0 a0 b0 fy fz trivial

end Perennial.math.big
