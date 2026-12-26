/-
What `slices.Compact` and `slices.CompactFunc` compute, `compactBy`, and the pure facts of their loops.
-/
module

public import Perennial.Proof.slices.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace slices

section pure
variable {V : Type} (eqv : V → V → Bool)

/-- The elements of a list that follow `prev`, without each one that `eqv` answers `true` on with the
element just before it in the list. -/
def compactAfter : V → List V → List V
  | _, [] => []
  | prev, x :: xs => if eqv x prev then compactAfter x xs else x :: compactAfter x xs

/-- `xs` without each element `x` that follows a `y` with `eqv x y`. With `eqv` an equivalence
this keeps the first element of every run of equivalent ones. -/
def compactBy : List V → List V
  | [] => []
  | x :: xs => x :: compactAfter eqv x xs

theorem compactAfter_snoc (p a b : V) (l : List V) :
    compactAfter eqv p (l ++ [a, b]) =
      compactAfter eqv p (l ++ [a]) ++ if eqv b a then [] else [b] := by
  induction l generalizing p with
  | nil =>
    simp only [List.nil_append, compactAfter]
    cases eqv a p <;> cases eqv b a <;> simp
  | cons c l ih =>
    simp only [List.cons_append, compactAfter, ih]
    split <;> simp

theorem compactBy_snoc (a b : V) (l : List V) :
    compactBy eqv (l ++ [a, b]) = compactBy eqv (l ++ [a]) ++ if eqv b a then [] else [b] := by
  cases l with
  | nil => simp only [List.nil_append, compactBy, compactAfter]; split <;> simp
  | cons c l => simp only [List.cons_append, compactBy, compactAfter_snoc]

theorem compactBy_take_succ (xs : List V) (j : Nat) (hj : 0 < j) (a b : V)
    (ha : xs[j - 1]? = some a) (hb : xs[j]? = some b) :
    compactBy eqv (xs.take (j + 1)) =
      compactBy eqv (xs.take j) ++ if eqv b a then [] else [b] := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ha
  have h1 : xs.take (i + 1) = xs.take i ++ [a] := by rw [List.take_add_one, ha]; rfl
  have h2 : xs.take (i + 1 + 1) = xs.take i ++ [a, b] := by rw [List.take_add_one, hb, h1]; simp
  rw [h2, h1, compactBy_snoc]

/-- The inner loop: `K` is the index of the first element left out, `w` where the next kept one
goes, and `K + j` the index of the next one read. -/
def CompactInv (xs ys : List V) (K w j : Nat) : Prop :=
  ys.length = xs.length ∧ w < K + j ∧ ys.take w = compactBy eqv (xs.take (K + j)) ∧
    ∀ i, K + j - 1 ≤ i → ys[i]? = xs[i]?

variable {eqv}

theorem compactInv_init (xs : List V) (K : Nat) (hK : 0 < K) (a b : V)
    (ha : xs[K]? = some a) (hb : xs[K - 1]? = some b) (hab : eqv a b = true)
    (h : compactBy eqv (xs.take K) = xs.take K) : CompactInv eqv xs xs K K 1 := by
  refine ⟨rfl, by omega, ?_, fun i _ => rfl⟩
  rw [compactBy_take_succ eqv xs K hK b a hb ha, ite_eq_left hab, h, List.append_nil]

theorem CompactInv.skip {xs ys : List V} {K w j : Nat} (h : CompactInv eqv xs ys K w j)
    (hj : 0 < j) (a b : V) (ha : ys[K + j]? = some a) (hb : ys[K + j - 1]? = some b)
    (hab : eqv a b = true) : CompactInv eqv xs ys K w (j + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h4 _ (by omega)] at ha hb
  refine ⟨h1, by omega, ?_, fun i hi => h4 i (by omega)⟩
  rw [h3, ← Nat.add_assoc, compactBy_take_succ eqv xs (K + j) (by omega) b a hb ha, ite_eq_left hab,
    List.append_nil]

theorem CompactInv.put {xs ys : List V} {K w j : Nat} (h : CompactInv eqv xs ys K w j)
    (hj : 0 < j) (a b : V) (ha : ys[K + j]? = some a) (hb : ys[K + j - 1]? = some b)
    (hab : eqv a b = false) : CompactInv eqv xs (ys.set w a) K (w + 1) (j + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl : K + j < ys.length := (List.getElem?_eq_some_iff.1 ha).1
  rw [h4 _ (by omega)] at ha hb
  refine ⟨by simpa using h1, by omega, ?_, fun i hi => ?_⟩
  · rw [← Nat.add_assoc, compactBy_take_succ eqv xs (K + j) (by omega) b a hb ha,
      ite_eq_right (by simp [hab]), ← h3, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
      List.getElem?_set_self (by omega)]
    rfl
  · rw [List.getElem?_set_ne (by omega)]; exact h4 i (by omega)

end pure

end slices

end Perennial
