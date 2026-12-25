/-
What `strings.Replace` and `strings.ReplaceAll` return for a non-empty `old`, `strings.replaceN`, and
its laws.
-/
module

public import Perennial.Proof.strings.Base

@[expose] public section

namespace Perennial.strings

/-- `s` with its first `k` non-overlapping instances of `old`, found left to right (as `countOcc`
counts them), replaced by `new`; all of them if there are at most `k`. -/
def replaceN (old new : GoString) : Nat → GoString → GoString
  | 0, s => s
  | k + 1, s =>
    if 0 ≤ internal.bytealg.index s old then
      s.take (internal.bytealg.index s old).toNat ++ new ++
        replaceN old new k (s.drop ((internal.bytealg.index s old).toNat + old.length))
    else s

theorem replaceN_zero (old new s : GoString) : replaceN old new 0 s = s := rfl

theorem replaceN_found (old new : GoString) (k : Nat) (s : GoString)
    (h : 0 ≤ internal.bytealg.index s old) :
    replaceN old new (k + 1) s =
      s.take (internal.bytealg.index s old).toNat ++ new ++
        replaceN old new k (s.drop ((internal.bytealg.index s old).toNat + old.length)) := by
  rw [replaceN, ite_eq_left h]

theorem replaceN_not_found (old new : GoString) (k : Nat) (s : GoString)
    (h : ¬ 0 ≤ internal.bytealg.index s old) : replaceN old new k s = s := by
  cases k with
  | zero => rfl
  | succ k => rw [replaceN, ite_eq_right h]

/-- No more instances are replaced than there are. -/
theorem replaceN_countOcc_le (old new : GoString) (hold : old ≠ []) :
    ∀ (k : Nat) (s : GoString), countOcc s old ≤ k →
      replaceN old new k s = replaceN old new (countOcc s old) s := by
  intro k
  induction k with
  | zero => intro s h; rw [Nat.le_zero.1 h]
  | succ k ih =>
    intro s h
    by_cases hf : 0 ≤ internal.bytealg.index s old
    · rw [countOcc_found s old hold hf] at h ⊢
      rw [replaceN_found _ _ _ _ hf, replaceN_found _ _ _ _ hf, ih _ (Nat.le_of_succ_le_succ h)]
    · rw [replaceN_not_found _ _ _ _ hf, replaceN_not_found _ _ _ _ hf]

/-- The length: each instance replaced trades `old`'s for `new`'s. -/
theorem replaceN_length (old new : GoString) (hold : old ≠ []) :
    ∀ (k : Nat) (s : GoString), k ≤ countOcc s old →
      (replaceN old new k s).length + k * old.length = s.length + k * new.length := by
  intro k
  induction k with
  | zero => intro s _; simp [replaceN_zero]
  | succ k ih =>
    intro s h
    by_cases hf : 0 ≤ internal.bytealg.index s old
    · rw [countOcc_found s old hold hf] at h
      have := ih _ (Nat.le_of_succ_le_succ h)
      have hb := (internal.bytealg.index_bounds s old).2 hf
      rw [replaceN_found _ _ _ _ hf]
      simp only [List.length_append, List.length_take, List.length_drop, Nat.succ_mul] at this ⊢
      omega
    · rw [countOcc_not_found s old hf] at h; omega

/-- Replacing `old` by itself changes nothing. -/
theorem replaceN_self (old : GoString) : ∀ (k : Nat) (s : GoString), replaceN old old k s = s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    by_cases hf : 0 ≤ internal.bytealg.index s old
    · rw [replaceN_found _ _ _ _ hf, ih]
      rcases internal.bytealg.index_cases s old with ⟨i, hi, hp, -⟩ | ⟨hi, -⟩
      · rw [hi, Int.toNat_natCast, ← List.drop_drop, List.append_assoc]
        obtain ⟨t, ht⟩ := hp
        rw [← ht, List.drop_left, ht, List.take_append_drop]
      · omega
    · exact replaceN_not_found _ _ _ _ hf

/-- Replacing every instance of one byte by another maps the bytes. -/
theorem replaceN_byte (a b : w8) : ∀ (k : Nat) (s : GoString), s.length ≤ k →
    replaceN [a] [b] k s = s.map fun c => if c = a then b else c := by
  intro k
  induction k with
  | zero => intro s h; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; rfl
  | succ k ih =>
    intro s h
    rcases internal.bytealg.index_cases s [a] with ⟨i, hi, hp, hmin⟩ | ⟨hi, hn⟩
    · have hc : s[i]? = some a := (internal.bytealg.singleton_prefix_drop s a i).1 hp
      obtain ⟨hil, hia⟩ := List.getElem?_eq_some_iff.1 hc
      have hs' : s = s.take i ++ a :: s.drop (i + 1) := by
        have h := List.take_append_drop i s
        rw [List.drop_eq_getElem_cons hil, hia] at h
        exact h.symm
      have htake : (s.take i).map (fun c => if c = a then b else c) = s.take i := by
        refine (List.map_congr_left fun c hm => ?_).trans (List.map_id _)
        obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hm
        rw [List.length_take] at hj
        refine ite_eq_right fun hca => hmin j (by omega) ?_
        rw [internal.bytealg.singleton_prefix_drop, ← hca, ← hjc, List.getElem_take]
        exact List.getElem?_eq_getElem (by omega)
      rw [replaceN_found _ _ _ _ (by rw [hi]; omega), hi, Int.toNat_natCast, List.length_singleton,
        ih _ (by simp only [List.length_drop]; omega)]
      conv => rhs; rw [hs']
      rw [List.map_append, List.map_cons, htake, ite_eq_left rfl, List.append_assoc,
        List.singleton_append]
    · rw [replaceN_not_found _ _ _ _ (by rw [hi]; omega)]
      symm
      refine (List.map_congr_left fun c hm => ?_).trans (List.map_id _)
      refine ite_eq_right fun hca => ?_
      obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hm
      refine hn j ((internal.bytealg.singleton_prefix_drop s a j).2 ?_)
      rw [← hca, ← hjc]; exact List.getElem?_eq_getElem hj

/-- `replaceN_byte`, for all the instances. -/
theorem replaceN_byte_all (a b : w8) (s : GoString) :
    replaceN [a] [b] (countOcc s [a]) s = s.map fun c => if c = a then b else c := by
  rw [← replaceN_countOcc_le _ _ (List.cons_ne_nil _ _) s.length s
    (by rw [countOcc_single a _ s (Nat.le_refl _)]; exact List.count_le_length)]
  exact replaceN_byte a b _ s (Nat.le_refl _)

end Perennial.strings

end
