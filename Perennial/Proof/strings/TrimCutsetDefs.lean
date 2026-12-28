/-
What `strings.TrimRight` and `strings.Trim` return for an ASCII cutset, and lemmas about it.
-/
module

public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace strings

/-- `s` without its longest suffix of bytes satisfying `p`. -/
def dropRightWhile (p : w8 → Bool) (s : GoString) : GoString := (s.reverse.dropWhile p).reverse

/-- What `strings.TrimRight(s, cutset)` returns: `s` without its longest suffix of bytes of
`cutset`. Go's `TrimRight` removes Unicode code points; for an ASCII `cutset` (every byte below
128, the only case `wp_TrimRight` covers) it removes bytes. -/
def trimRight (s cutset : GoString) : GoString := dropRightWhile (fun b => decide (b ∈ cutset)) s

/-- What `strings.Trim(s, cutset)` returns, for an ASCII `cutset`: `s` without its longest suffix
and then its longest prefix of bytes of `cutset`. -/
def trim (s cutset : GoString) : GoString := trimLeft (trimRight s cutset) cutset

@[simp] theorem dropRightWhile_nil (p : w8 → Bool) : dropRightWhile p [] = [] := rfl

theorem dropRightWhile_concat_pos (p : w8 → Bool) (s : GoString) (b : w8) (h : p b = true) :
    dropRightWhile p (s ++ [b]) = dropRightWhile p s := by
  unfold dropRightWhile
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons_of_pos h]

theorem dropRightWhile_concat_neg (p : w8 → Bool) (s : GoString) (b : w8) (h : ¬ p b = true) :
    dropRightWhile p (s ++ [b]) = s ++ [b] := by
  unfold dropRightWhile
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons_of_neg h,
    List.reverse_cons, List.reverse_reverse]

theorem dropRightWhile_false (s : GoString) : dropRightWhile (fun _ => false) s = s := by
  unfold dropRightWhile
  cases h : s.reverse with
  | nil => rw [List.reverse_eq_nil_iff.1 h]; rfl
  | cons b t => rw [List.dropWhile_cons_of_neg (by simp), ← h, List.reverse_reverse]

theorem trimLeft_nil_cutset (s : GoString) : trimLeft s [] = s := by
  unfold trimLeft
  cases s with
  | nil => rfl
  | cons b t => simp

theorem trimRight_nil_cutset (s : GoString) : trimRight s [] = s := by
  unfold trimRight
  simp only [List.not_mem_nil, decide_false]
  exact dropRightWhile_false s

/-- A string with no byte of the cutset is unchanged. -/
theorem trim_eq_self (s cutset : GoString) (h : ∀ b ∈ s, b ∉ cutset) : trim s cutset = s := by
  have hr : trimRight s cutset = s := by
    rcases List.eq_nil_or_concat s with rfl | ⟨t, b, rfl⟩
    · rfl
    · have hb : b ∉ cutset := h b (by simp)
      rw [List.concat_eq_append]
      exact dropRightWhile_concat_neg (fun b => decide (b ∈ cutset)) t b (by simpa using hb)
  unfold trim
  rw [hr]
  unfold trimLeft
  cases s with
  | nil => rfl
  | cons b t =>
    have hb : b ∉ cutset := h b (by simp)
    exact List.dropWhile_cons_of_neg (p := fun b => decide (b ∈ cutset)) (by simpa using hb)

example : trim (go!"[::1]") (go!"[]") = go!"::1" := by decide
example : trim (go!"[]") (go!"[]") = [] := by decide
example : trim (go!"a[b") (go!"[]") = go!"a[b" := by decide

end strings

end Perennial
