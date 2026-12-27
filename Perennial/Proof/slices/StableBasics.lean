/-
Shared definitions of the proofs of the stable sort (`SortStableFunc`, `stableCmpFunc`,
`symMergeCmpFunc`, `rotateCmpFunc`, `swapRangeCmpFunc`, and `insertionSortCmpFunc`, which it calls):

* `StableSame R xs xs'`: elements that `R` does not order are in the same order in `xs` and `xs'`;
* `Reindexed f xs xs'`: `xs'[t]` is `xs[f t]`, with the index maps `swapIdx` (an exchange of two
  ranges) and `rotIdx` (a rotation of two adjacent blocks);
* `cmpImplementsOn R D cmp`: `cmpImplements` for the elements satisfying `D` only.
-/
module

public import Perennial.Proof.slices.SortBasics

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace slices

/-! ### Stability -/

section stable
variable {E : Type} (R : E → E → Prop)

open Classical in
/-- The elements of `xs` that `R` orders neither before nor after `x`, in order. -/
def equalTo (x : E) (xs : List E) : List E := xs.filter (fun y => decide (¬ R x y ∧ ¬ R y x))

/-- Reordering `xs` into `xs'` was stable: the elements that compare equal to any given one are
the same, in the same order. -/
def StableSame (xs xs' : List E) : Prop := ∀ x, equalTo R x xs = equalTo R x xs'

theorem stableSame_refl (xs : List E) : StableSame R xs xs := fun _ => rfl

variable {R} in
theorem StableSame.trans {xs ys zs : List E} (h1 : StableSame R xs ys) (h2 : StableSame R ys zs) :
    StableSame R xs zs := fun x => (h1 x).trans (h2 x)

/-- Exchanging two adjacent blocks is stable if every element of the second is less than every
element of the first. -/
theorem stableSame_blocks [SWO : StrictWeakOrder R] (p u v q : List E)
    (h : ∀ x ∈ u, ∀ y ∈ v, R y x) :
    StableSame R (p ++ (u ++ (v ++ q))) (p ++ (v ++ (u ++ q))) := by
  intro z
  have hc : equalTo R z u = [] ∨ equalTo R z v = [] := by
    by_cases hu : equalTo R z u = []
    · exact Or.inl hu
    right
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hu
    simp only [equalTo, List.mem_filter, decide_eq_true_eq] at hx
    simp only [equalTo, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro y hy hzy
    have hyx := SWO.strict_weak_order_equiv.trans (x := y) (y := z) (z := x) ⟨hzy.2, hzy.1⟩ hx.2
    exact hyx.1 (h x hx.1 y hy)
  simp only [equalTo] at hc
  simp only [equalTo, List.filter_append]
  rcases hc with hc | hc <;> rw [hc] <;> simp

end stable

/-! ### Reorderings given by a map of the indices -/

section reindex
variable {E : Type}

/-- `xs'` has at each index `t` the element of `xs` at `f t`. -/
def Reindexed (f : Nat → Nat) (xs xs' : List E) : Prop :=
  xs'.length = xs.length ∧ ∀ t : Nat, xs'[t]? = xs[f t]?

/-- The indices after exchanging the ranges `[a, a+n)` and `[b, b+n)`. -/
def swapIdx (a b n t : Nat) : Nat :=
  if a ≤ t ∧ t < a + n then t - a + b else if b ≤ t ∧ t < b + n then t - b + a else t

/-- The indices after rotating the adjacent blocks `u = [a, m)` and `v = [m, b)` into `v u`. -/
def rotIdx (a m b t : Nat) : Nat :=
  if a ≤ t ∧ t < a + (b - m) then t - a + m
  else if a + (b - m) ≤ t ∧ t < b then t - (b - m) else t

theorem Reindexed.trans {f g h : Nat → Nat} {xs ys zs : List E} (H1 : Reindexed f xs ys)
    (H2 : Reindexed g ys zs) (hh : ∀ t, f (g t) = h t) : Reindexed h xs zs :=
  ⟨H2.1.trans H1.1, fun t => by rw [H2.2, H1.2, hh]⟩

theorem reindexed_id {f : Nat → Nat} (xs : List E) (h : ∀ t, f t = t) : Reindexed f xs xs :=
  ⟨rfl, fun t => by rw [h]⟩

theorem Reindexed.congr {f g : Nat → Nat} {xs ys : List E} (H : Reindexed f xs ys)
    (h : ∀ t, f t = g t) : Reindexed g xs ys :=
  ⟨H.1, fun t => by rw [H.2, h]⟩

/-- The two stores of Go's `data[i], data[j] = data[j], data[i]`. -/
theorem reindexed_set2 (xs : List E) (i j : Nat) (xi xj : E) (hi : xs[i]? = some xi)
    (hj : xs[j]? = some xj) : Reindexed (swapIdx i j 1) xs ((xs.set i xj).set j xi) := by
  have li := lookup_lt_Some hi
  have lj := lookup_lt_Some hj
  refine ⟨by simp, fun t => ?_⟩
  by_cases h1 : t = j
  · subst h1
    rw [List.getElem?_set_self (by simp; omega)]
    have e : swapIdx i t 1 t = i := by unfold swapIdx; (repeat' split) <;> omega
    rw [e, hi]
  · rw [List.getElem?_set_ne (by omega)]
    by_cases h2 : t = i
    · subst h2
      rw [List.getElem?_set_self (by omega)]
      have e : swapIdx t j 1 t = j := by unfold swapIdx; (repeat' split) <;> omega
      rw [e, hj]
    · rw [List.getElem?_set_ne (by omega)]
      have e : swapIdx i j 1 t = t := by unfold swapIdx; (repeat' split) <;> omega
      rw [e]

theorem rotIdx_lo {s m e t : Nat} (h : t < s) (h1 : s ≤ m) (h2 : m ≤ e) : rotIdx s m e t = t := by
  unfold rotIdx; (repeat' split) <;> omega

theorem rotIdx_snd {s m e t : Nat} (h : s ≤ t) (h' : t < s + (e - m)) :
    rotIdx s m e t = t - s + m := by
  unfold rotIdx; (repeat' split) <;> omega

theorem rotIdx_fst {s m e t : Nat} (h : s + (e - m) ≤ t) (h' : t < e) :
    rotIdx s m e t = t - (e - m) := by
  unfold rotIdx; (repeat' split) <;> omega

theorem rotIdx_hi {s m e t : Nat} (h : e ≤ t) (h1 : s ≤ m) (h2 : m ≤ e) : rotIdx s m e t = t := by
  unfold rotIdx; (repeat' split) <;> omega

/-- A rotation as a rearrangement of blocks. -/
theorem reindexed_rot_blocks {xs xs' : List E} {s m e : Nat} (h1 : s ≤ m) (h2 : m ≤ e)
    (h3 : e ≤ xs.length) (H : Reindexed (rotIdx s m e) xs xs') :
    ∃ p u v q : List E, xs = p ++ (u ++ (v ++ q)) ∧ xs' = p ++ (v ++ (u ++ q)) ∧
      (∀ x ∈ u, ∃ i : Nat, s ≤ i ∧ i < m ∧ xs[i]? = some x) ∧
      (∀ y ∈ v, ∃ j : Nat, m ≤ j ∧ j < e ∧ xs[j]? = some y) := by
  refine ⟨xs.take s, (xs.drop s).take (m - s), (xs.drop m).take (e - m), xs.drop e,
    ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem?
    intro t
    simp only [List.getElem?_append, List.length_take, List.length_drop, List.getElem?_take,
      List.getElem?_drop]
    (repeat' split) <;> first | rfl | omega | (congr 1; omega)
  · apply List.ext_getElem?
    intro t
    rw [H.2 t]
    simp only [List.getElem?_append, List.length_take, List.length_drop, List.getElem?_take,
      List.getElem?_drop]
    unfold rotIdx
    (repeat' split) <;> first | rfl | omega | (congr 1; omega)
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    rw [List.getElem?_take] at hi
    split at hi
    · rw [List.getElem?_drop] at hi
      exact ⟨s + i, by omega, by omega, hi⟩
    · cases hi
  · intro y hy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
    rw [List.getElem?_take] at hj
    split at hj
    · rw [List.getElem?_drop] at hj
      exact ⟨m + j, by omega, by omega, hj⟩
    · cases hj

theorem Reindexed.rot_perm {xs xs' : List E} {s m e : Nat} (H : Reindexed (rotIdx s m e) xs xs')
    (h1 : s ≤ m) (h2 : m ≤ e) (h3 : e ≤ xs.length) : xs ≡ₚ xs' := by
  obtain ⟨p, u, v, q, e1, e2, -, -⟩ := reindexed_rot_blocks h1 h2 h3 H
  rw [e1, e2]
  exact (List.perm_append_left_iff p).2 (List.perm_append_comm_assoc u v q)

theorem Reindexed.rot_stable (R : E → E → Prop) [StrictWeakOrder R] {xs xs' : List E}
    {s m e : Nat} (H : Reindexed (rotIdx s m e) xs xs')
    (h1 : s ≤ m) (h2 : m ≤ e) (h3 : e ≤ xs.length)
    (hR : ∀ (i j : Nat) x y, s ≤ i → i < m → m ≤ j → j < e →
      xs[i]? = some x → xs[j]? = some y → R y x) : StableSame R xs xs' := by
  obtain ⟨p, u, v, q, e1, e2, hu, hv⟩ := reindexed_rot_blocks h1 h2 h3 H
  rw [e1, e2]
  apply stableSame_blocks
  intro x hx y hy
  obtain ⟨i, i1, i2, hi⟩ := hu x hx
  obtain ⟨j, j1, j2, hj⟩ := hv y hy
  exact hR i j x y i1 i2 j1 j2 hi hj

/-- One step of an insertion sort is stable: `xs[j-1]` and a lesser `xs[j]` are exchanged. -/
theorem stableSame_swap (R : E → E → Prop) [StrictWeakOrder R] (xs : List E) (j : Nat) (x0 x1 : E)
    (hj : 0 < j) (h0 : xs[j]? = some x0) (h1 : xs[j - 1]? = some x1) (hR : R x0 x1) :
    StableSame R xs ((xs.set j x1).set (j - 1) x0) := by
  have lj := lookup_lt_Some h0
  have H : Reindexed (rotIdx (j - 1) j (j + 1)) xs ((xs.set j x1).set (j - 1) x0) :=
    (reindexed_set2 xs j (j - 1) x0 x1 h0 h1).congr (fun t => by
      unfold swapIdx rotIdx; (repeat' split) <;> omega)
  refine H.rot_stable R (by omega) (by omega) (by omega) ?_
  intro i i' x y a1 a2 a3 a4 hx hy
  have e1 : i = j - 1 := by omega
  have e2 : i' = j := by omega
  subst e1 e2
  rw [h1] at hx; rw [h0] at hy; cases hx; cases hy
  exact hR

end reindex

/-! ### The comparison function on some elements only -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {E : Type} (R : E → E → Prop) (D : E → Prop)

/-- `cmp` implements `R` on the elements satisfying `D`. `cmpImplements` asks this of every `x` and
`y` of type `E`; a comparison that panics on some values of its Go type (the comparison of
`reflect.Value`s of `internal/fmtsort` on the zero `Value`) only implements `R` on a `D`. What
`cmp` reads must be persistent (read-only for good) or in an invariant. -/
def cmpImplementsOn (cmp_code : GoFunc) : IProp GF :=
  iprop(∀ (x y : E),
    {{ ⌜D x ∧ D y⌝ }}
      (App (App (Val #cmp_code) (Val #x)) (Val #y))
    {{ (r : w64), RET #r; ⌜sint.Z r < 0 ↔ R x y⌝ }})

instance cmpImplementsOn_persistent (cmp_code : GoFunc) :
    Persistent (cmpImplementsOn (GF := GF) R D cmp_code) := by
  unfold cmpImplementsOn; infer_instance

/-- A call of the comparison function, with `cmpImplementsOn` kept folded (as `ins_wp_cmp`). -/
theorem wp_cmpOn (cmp_code : GoFunc) {x y : E} (hx : D x) (hy : D y) :
    {{ cmpImplementsOn (GF := GF) R D cmp_code }}
      (App (App (Val #cmp_code) (Val #x)) (Val #y))
    {{ (r : w64), RET #r; ⌜sint.Z r < 0 ↔ R x y⌝ }} := by
  iintro %Φ #Hc HΦ
  unfold cmpImplementsOn
  iapply Hc $$ [] HΦ
  ipureintro
  exact ⟨hx, hy⟩

theorem cmpImplements_on (cmp_code : GoFunc) :
    cmpImplements (GF := GF) R cmp_code ⊢ cmpImplementsOn R D cmp_code := by
  unfold cmpImplements cmpImplementsOn
  iintro #Hc %x %y
  imodintro
  iintro %Φ _ HΦ
  iapply Hc $$ [] HΦ
  itrivial

end proof

/-- Prove a conjunction whose first half follows from the second. -/
theorem and_of_right {A B : Prop} (h : B → A) (hB : B) : A ∧ B := ⟨h hB, hB⟩

theorem perm_forall {E : Type} {D : E → Prop} {xs xs' : List E} (h : xs ≡ₚ xs')
    (H : ∀ x ∈ xs, D x) : ∀ x ∈ xs', D x := fun x hx => H x (h.mem_iff.2 hx)

theorem perm_lookup {E : Type} {D : E → Prop} {xs xs' : List E} (h : xs ≡ₚ xs')
    (H : ∀ x ∈ xs, D x) {i : Nat} {x : E} (hx : xs'[i]? = some x) : D x :=
  perm_forall h H x (List.mem_of_getElem? hx)

end slices

end Perennial
end
