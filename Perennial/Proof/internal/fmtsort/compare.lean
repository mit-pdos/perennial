/-
The proof of `internal.fmtsort.compare` (at strings, booleans and integers).
-/
module

public import Perennial.Spec.internal.fmtsort.compare
public import Perennial.Spec.cmp.Compare
public import Perennial.Spec.reflect.Value__Type
public import Perennial.Spec.reflect.Value__Kind
public import Perennial.Spec.reflect.Value__Int
public import Perennial.Spec.reflect.Value__Uint
public import Perennial.Spec.reflect.Value__String
public import Perennial.Spec.reflect.Value__Bool
public import Perennial.Proof.reflect.HoldsLemmas

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The result of `cmp.Compare` for an irreflexive and transitive `lt`, as `comparesKeys` states
it. -/
theorem internal.fmtsort.compare_sign {V : Type} {lt : V → V → Prop} (hirr : ∀ x, ¬ lt x x)
    (htr : ∀ x y z, lt x y → lt y z → lt x z) {r : w64} {x y : V}
    (h : (sint.Z r = -1 ∧ lt x y) ∨ (sint.Z r = 0 ∧ x = y) ∨ (sint.Z r = 1 ∧ lt y x)) :
    (sint.Z r < 0 ↔ lt x y) ∧ (0 < sint.Z r ↔ lt y x) := by
  rcases h with ⟨hr, h⟩ | ⟨hr, rfl⟩ | ⟨hr, h⟩
  · exact ⟨⟨fun _ => h, fun _ => by omega⟩,
      ⟨fun h' => by omega, fun h' => absurd (htr _ _ _ h h') (hirr _)⟩⟩
  · exact ⟨⟨fun h' => by omega, fun h' => absurd h' (hirr _)⟩,
      ⟨fun h' => by omega, fun h' => absurd h' (hirr _)⟩⟩
  · exact ⟨⟨fun h' => by omega, fun h' => absurd (htr _ _ _ h h') (hirr _)⟩,
      ⟨fun _ => h, fun _ => by omega⟩⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

-- From the start of `compare` to its `switch`, for `Value`s of a type of kind `$k` (`$hk`).
set_option hygiene false in
local macro "compare_start" hk:term : tactic => `(tactic| (
  wp_start as ⟨Ha, Hb⟩
  icases reflect.Value.holds_indirect $hk (by omega) (by omega) rfl a dqa x $$ Ha
    with ⟨%qa, %ha, Hqa, Ha⟩
  icases reflect.Value.holds_indirect $hk (by omega) (by omega) rfl b dqb y $$ Hb
    with ⟨%qb, %hb, Hqb, Hb⟩
  obtain ⟨hta, hia, hma, hna⟩ := ha
  obtain ⟨htb, hib, hmb, hnb⟩ := hb
  wp_auto
  wp_apply wp_Type a hna hma
  wp_apply wp_Type b hnb hmb
  rw [hta, htb]
  unfold go.tok
  wp_auto
  wp_apply wp_Kind a
  rw [hia.2]
  wp_auto))

theorem internal.fmtsort.compare.wp_proof
    (wp_Type : reflect.Value.Type.spec (GF := GF) (hG := hG))
    (wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG))
    (wp_Int : reflect.Value.Int.spec (GF := GF) (hG := hG))
    (wp_Uint : reflect.Value.Uint.spec (GF := GF) (hG := hG))
    (wp_String : reflect.Value.String.spec (GF := GF) (hG := hG))
    (wp_Bool : reflect.Value.Bool.spec (GF := GF) (hG := hG))
    (wp_Compare : cmp.Compare.spec (GF := GF) (hG := hG)) :
    internal.fmtsort.compare.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T _ _ a b dqa dqb x y
    have hk : go.kindOf go.string = some 24 := by
      simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint,
        go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64,
        go.complex64, go.complex128, go.string]
    compare_start hk
    wp_apply wp_String.1 (T := T) a qa dqa x hia $$ [$Hqa] as Hqa
    wp_apply wp_String.1 (T := T) b qb dqb y hib $$ [$Hqb] as Hqb
    wp_apply wp_Compare.1 x y as %r %hr
    iapply HΦ
    isplitl [Hqa Ha]; · iapply Ha $$ Hqa
    isplitl [Hqb Hb]; · iapply Hb $$ Hqb
    ipureintro
    exact compare_sign go.goStringLt_irrefl (fun _ _ _ h1 h2 => go.goStringLt_trans h1 h2) hr
  · intro T _ _ a b dqa dqb x y
    have hk : go.kindOf go.bool = some 1 := by
      simp [go.kindOf, List.find?, go.bool]
    compare_start hk
    wp_apply wp_Bool (T := T) a qa dqa x hia $$ [$Hqa] as Hqa
    wp_apply wp_Bool (T := T) b qb dqb y hib $$ [$Hqb] as Hqb
    cases x <;> cases y <;>
    · wp_auto
      iapply HΦ
      isplitl [Hqa Ha]; · iapply Ha $$ Hqa
      isplitl [Hqb Hb]; · iapply Hb $$ Hqb
      ipureintro
      decide
  · intro K _ _ T u _ _ _ k f _ hk h1 h2 a b dqa dqb x y
    have hu := reflect.not_interface_of_kind hk (by omega)
    have hc := reflect.convertExposed_of_kind (T := T) hk (by omega)
    have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
    · compare_start hk
      wp_apply wp_Int (T := T) (u := u) a qa dqa x (f x) hu.1 hu.2 hc hia (by simp) $$ [$Hqa] as Hqa
      wp_apply wp_Int (T := T) (u := u) b qb dqb y (f y) hu.1 hu.2 hc hib (by simp) $$ [$Hqb] as Hqb
      wp_apply wp_Compare.2.2.1 (f x) (f y) as %r %hr
      iapply HΦ
      isplitl [Hqa Ha]; · iapply Ha $$ Hqa
      isplitl [Hqb Hb]; · iapply Hb $$ Hqb
      ipureintro
      exact compare_sign (lt := fun x y : w64 => sint.Z x < sint.Z y) (fun _ => by omega)
        (fun _ _ _ h1 h2 => by omega) hr
  · intro K _ _ T u _ _ _ k f _ hk h1 h2 a b dqa dqb x y
    have hu := reflect.not_interface_of_kind hk (by omega)
    have hc := reflect.convertExposed_of_kind (T := T) hk (by omega)
    have hk' : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · compare_start hk
      wp_apply wp_Uint (T := T) (u := u) a qa dqa x (f x) hu.1 hu.2 hc hia (by simp) $$ [$Hqa]
        as Hqa
      wp_apply wp_Uint (T := T) (u := u) b qb dqb y (f y) hu.1 hu.2 hc hib (by simp) $$ [$Hqb]
        as Hqb
      wp_apply wp_Compare.2.2.2.2.2.2.2.1 (f x) (f y) as %r %hr
      iapply HΦ
      isplitl [Hqa Ha]; · iapply Ha $$ Hqa
      isplitl [Hqb Hb]; · iapply Hb $$ Hqb
      ipureintro
      exact compare_sign (lt := fun x y : w64 => uint.Z x < uint.Z y) (fun _ => by omega)
        (fun _ _ _ h1 h2 => by omega) hr

end proof

end Perennial
