/- Signed products in the Karatsuba recursion. -/
module

public import Perennial.Proof.math.big.ChunkMultiply

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : math.big.Assumptions]

/-- Karatsuba constructs separate Int headers for its input halves.
The output header refers to a caller-supplied scratch region. -/
theorem wp_mul_headers {N : Nat} (mul : fixedMul (GF := GF) (hG := hG) N)
    (p : Loc) (b : GoSlice) (F : IProp GF) (u v w : Loc) (z x y : GoSlice)
    (sz sx sy : Bool) (zs xs ys : List w64) (dx dy : DFrac)
    (hne : v ≠ w)
    (hx : apart (GF := GF) (hG := hG) z x) (hy : apart (GF := GF) (hG := hG) z y)
    (hl : xs.length + ys.length ≤ zs.length) (hn : xs.length + ys.length ≤ N)
    (frame : ProductFrame b F z x y xs ys dx dy) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
       u ↦ Int'.mk sz z ∗ v ↦ Int'.mk sx x ∗ w ↦ Int'.mk sy y ∗
       F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (u @!! go.GoType.PointerType Int'.ty @!! go!"mul"))
        (Val #p)) (Val #v)) (Val #w))
    {{ RET #(); ∃ (r : GoSlice) (rs : List w64) (sr : Bool), stackAfter p b ∗
        u ↦ Int'.mk sr r ∗ v ↦ Int'.mk sx x ∗ w ↦ Int'.mk sy y ∗
        F ∗ z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs * natValue ys) ∧
          (sint.nat r.len = 0 → sr = false) ∧
          (if sr then -(natValue xs * natValue ys) else natValue xs * natValue ys) =
            (if sx then -natValue xs else natValue xs) * (if sy then -natValue ys else natValue ys)⌝ }} := by
  wp_start as ⟨Hp, Hu, Hv, Hw, HF, Hz, Hx, Hy⟩
  wp_auto
  rw [decide_eq_false hne]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_mul_scratch mul p b F z z x y zs xs ys dx dy (slice_slice_trivial _)
    hx hy hl hn frame $$ [$Hp $HF $Hz $Hx $Hy] as %r ⟨%rs, Hp, HF, Hz, Hx, Hy, %hr⟩
  have hb := hr.bounds
  wp_if_destruct
  all_goals
    iapply HΦ
    iexists r, rs, _
    iframe
    ipureintro
  · refine ⟨hr, by intro h; exfalso; word, ?_⟩
    cases sx <;> cases sy <;> simp [Int.neg_mul, Int.mul_neg]
  have hv := hr.result
  rw [show sint.nat r.len = 0 by word, List.take_zero, natValue] at hv
  refine ⟨hr, fun _ => rfl, ?_⟩
  cases sx <;> cases sy <;> simp [Int.neg_mul, Int.mul_neg, ← hv]


end Perennial.math.big
