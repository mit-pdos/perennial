/-
What `strings.SplitN`, `genSplit` and `explode` return, and lemmas about it.
-/
module

public import Perennial.Proof.strings.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace strings

/-- `s` cut after at most `k` instances of `sep`, found left to right without overlap: each piece
before a cut ends `sepSave` bytes into the instance (so `0` drops `sep` and `sep.length` keeps it),
the next one starts after the instance, and the last piece is the uncut remainder. -/
def cutAux (sep : GoString) (sepSave : Nat) : Nat → GoString → List GoString
  | 0, s => [s]
  | k + 1, s =>
    if 0 ≤ internal.bytealg.index s sep then
      s.take ((internal.bytealg.index s sep).toNat + sepSave) ::
        cutAux sep sepSave k (s.drop ((internal.bytealg.index s sep).toNat + sep.length))
    else [s]

/-- `s` cut into `k` pieces: the UTF-8 sequences of its first `k - 1` runes, as a range loop decodes
them (`go.decodeRune`; an invalid sequence is one byte), and the remainder. -/
def explodeCut : Nat → GoString → List GoString
  | 0, _ => []
  | 1, s => [s]
  | k + 2, s => s.take (go.decodeRune s 0).2 :: explodeCut (k + 1) (s.drop (go.decodeRune s 0).2)

/-- What `explode(s, n)` returns: the UTF-8 sequences of `s`, one per rune, but at most `n` pieces
for an `n ≥ 0`, the last one then being the remainder. -/
def explodePieces (s : GoString) (n : Int) : List GoString :=
  explodeCut (if 0 ≤ n ∧ n ≤ (go.runes s).length then n.toNat else (go.runes s).length) s

/-- What `genSplit(s, sep, sepSave, n)` returns: no piece for `n = 0`; the UTF-8 sequences for an
empty `sep` (`explodePieces`); otherwise `s` cut after the instances of `sep` (`cutAux`), into at most
`n` pieces for an `n > 0`, and after every instance for an `n < 0` (there are at most `len(s)`). -/
def splitPieces (s sep : GoString) (sepSave : Nat) (n : Int) : List GoString :=
  if n = 0 then [] else
  if sep = [] then explodePieces s n else
  cutAux sep sepSave (if 0 < n then (n - 1).toNat else s.length) s

/-- What `strings.SplitN(s, sep, n)` returns: the substrings of `s` between the instances of `sep`
(for an empty `sep`, the UTF-8 sequences of `s`), at most `n` of them for an `n > 0`, the last one
then being the unsplit remainder; none for `n = 0`; all for an `n < 0`. For a non-empty `sep` in
terms of `split`: `splitN_neg` and `splitN_pos`. -/
def splitN (s sep : GoString) (n : Int) : List GoString := splitPieces s sep 0 n

theorem countOcc_le (sep : GoString) (hsep : sep ≠ []) :
    ∀ (n : Nat) (s : GoString), s.length ≤ n → countOcc s sep ≤ s.length := by
  intro n
  induction n with
  | zero =>
    intro s hs
    by_cases h : 0 ≤ internal.bytealg.index s sep
    · have := (internal.bytealg.index_bounds s sep).2 h
      have := List.length_pos_iff.2 hsep
      omega
    · rw [countOcc_not_found s sep h]; omega
  | succ n ih =>
    intro s hs
    by_cases h : 0 ≤ internal.bytealg.index s sep
    · have h1 := (internal.bytealg.index_bounds s sep).2 h
      have h2 := List.length_pos_iff.2 hsep
      have h3 := ih (s.drop ((internal.bytealg.index s sep).toNat + sep.length))
        (by simp only [List.length_drop]; omega)
      rw [countOcc_found s sep hsep h]
      simp only [List.length_drop] at h3
      omega
    · rw [countOcc_not_found s sep h]; omega

/-- Any bound that is at least the number of instances cuts at all of them. -/
theorem cutAux_all (sep : GoString) (hsep : sep ≠ []) (sepSave : Nat) :
    ∀ (k : Nat) (s : GoString), countOcc s sep ≤ k →
      cutAux sep sepSave k s = cutAux sep sepSave (countOcc s sep) s := by
  intro k
  induction k with
  | zero => intro s h; rw [Nat.le_zero.1 h]
  | succ k ih =>
    intro s h
    by_cases hi : 0 ≤ internal.bytealg.index s sep
    · rw [countOcc_found s sep hsep hi] at h ⊢
      simp only [cutAux, ite_eq_left hi]
      rw [ih _ (by omega)]
    · rw [countOcc_not_found s sep hi]
      simp only [cutAux, ite_eq_right hi]

/-- Cutting with `sepSave = 0`, in terms of `split`: its first `k` fields and the rest of `s`. -/
theorem cutAux_split (sep : GoString) (hsep : sep ≠ []) :
    ∀ (k : Nat) (s : GoString), cutAux sep 0 k s =
      if (split s sep).length ≤ k then split s sep
      else (split s sep).take k ++ [sep.intercalate ((split s sep).drop k)] := by
  intro k
  induction k with
  | zero =>
    intro s
    have := List.length_pos_iff.2 (split_ne_nil s sep)
    rw [ite_eq_right (by omega)]
    simp [cutAux, intercalate_split]
  | succ k ih =>
    intro s
    rw [split_index s sep hsep]
    by_cases hi : 0 ≤ internal.bytealg.index s sep
    · simp only [cutAux, ite_eq_left hi, ih, Nat.add_zero, List.length_cons,
        Nat.add_le_add_iff_right, List.take_succ_cons, List.drop_succ_cons]
      split <;> rfl
    · simp only [cutAux, ite_eq_right hi]
      rw [ite_eq_left (by simp)]

theorem cutAux_eq_split (s sep : GoString) (hsep : sep ≠ []) :
    ∀ k, countOcc s sep ≤ k → cutAux sep 0 k s = split s sep := by
  intro k hk
  have h := cutAux_split sep hsep (max k (split s sep).length) s
  rw [ite_eq_left (Nat.le_max_right _ _), cutAux_all sep hsep 0 _ s (by omega)] at h
  rw [cutAux_all sep hsep 0 k s hk, h]

/-- `strings.SplitN` with a negative `n` returns what `strings.Split` does. -/
theorem splitN_neg (s sep : GoString) (hsep : sep ≠ []) (n : Int) (hn : n < 0) :
    splitN s sep n = split s sep := by
  unfold splitN splitPieces
  rw [ite_eq_right (by omega), ite_eq_right hsep, ite_eq_right (by omega)]
  exact cutAux_eq_split s sep hsep _ (countOcc_le sep hsep _ s (Nat.le_refl _))

/-- `strings.SplitN` with a positive `n`: the fields of `strings.Split` if they are at most `n`, else
the first `n - 1` of them and the unsplit remainder (the other fields joined by `sep`). -/
theorem splitN_pos (s sep : GoString) (hsep : sep ≠ []) (n : Nat) (hn : 0 < n) :
    splitN s sep n =
      if (split s sep).length ≤ n then split s sep
      else (split s sep).take (n - 1) ++ [sep.intercalate ((split s sep).drop (n - 1))] := by
  unfold splitN splitPieces
  rw [ite_eq_right (by omega), ite_eq_right hsep, ite_eq_left (by omega),
    show ((n : Int) - 1).toNat = n - 1 by omega, cutAux_split sep hsep]
  by_cases h : (split s sep).length ≤ n - 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h]
    by_cases h' : (split s sep).length ≤ n
    · rw [ite_eq_left h']
      have hl : n - 1 < (split s sep).length := by omega
      have hd : (split s sep).drop (n - 1) = [(split s sep)[n - 1]] := by
        rw [List.drop_eq_getElem_cons hl, List.drop_eq_nil_of_le (by omega)]
      have := List.take_append_drop (n - 1) (split s sep)
      rw [hd] at this ⊢
      simpa [List.intercalate] using this
    · rw [ite_eq_right h']

/-! Tests of `splitN` and `explode`. -/

example : splitN go!"a.b.c" go!"." 2 = [go!"a", go!"b.c"] := by decide
example : splitN go!"a.b.c" go!"." 3 = [go!"a", go!"b", go!"c"] := by decide
example : splitN go!"a.b.c" go!"." 7 = [go!"a", go!"b", go!"c"] := by decide
example : splitN go!"a.b.c" go!"." (-1) = [go!"a", go!"b", go!"c"] := by decide
example : splitN go!"a.b.c" go!"." 0 = [] := by decide
example : splitN go!"a.b.c" go!"." 1 = [go!"a.b.c"] := by decide
example : splitN go!"" go!"." 3 = [go!""] := by decide
example : splitN go!"abc" go!"" 2 = [go!"a", go!"bc"] := by decide
example : splitN go!"abc" go!"" (-1) = [go!"a", go!"b", go!"c"] := by decide
example : splitN go!"" go!"" (-1) = [] := by decide
example : splitPieces go!"a.b.c" go!"." 1 2 = [go!"a.", go!"b.c"] := by decide

/-- One step of the loops of `genSplit` and `explode`: the next element of the result is stored over
the first zero of the made slice. -/
theorem set_append_replicate (fs : List GoString) (x z : GoString) (r : Nat) (hr : 0 < r) :
    (fs ++ List.replicate r z).set fs.length x = (fs ++ [x]) ++ List.replicate (r - 1) z := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp [List.replicate_succ]

end strings

end Perennial
