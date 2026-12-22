/-
What `strings.IndexFunc` returns, and lemmas about it.
-/
module

public import Perennial.Proof.strings.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace strings

/-- What `strings.IndexFunc(s, f)` returns for an `f` that computes `p`: the byte index of the first
rune of `s` (as a range loop decodes it) satisfying `p`, or `-1`. -/
def indexPred (p : w32 → Bool) (s : GoString) : Int :=
  match (go.runes s).find? (fun e => p e.2) with
  | some e => (e.1 : Int)
  | none => -1

theorem indexPred_eq_of (p : w32 → Bool) (s : GoString) (i : Nat) (e : Nat × w32)
    (h : (go.runes s)[i]? = some e) (he : p e.2 = true)
    (hmin : ∀ e' ∈ (go.runes s).take i, p e'.2 = false) : indexPred p s = e.1 := by
  have hl : i < (go.runes s).length := (List.getElem?_eq_some_iff.1 h).1
  have hs : go.runes s = (go.runes s).take i ++ e :: (go.runes s).drop (i + 1) := by
    have h' := List.take_append_drop i (go.runes s)
    rw [List.drop_eq_getElem_cons hl, (List.getElem?_eq_some_iff.1 h).2] at h'
    exact h'.symm
  unfold indexPred
  rw [hs, List.find?_append, List.find?_eq_none.2 (fun e' he' => by simp [hmin e' he'])]
  simp [he]

theorem indexPred_eq_neg (p : w32 → Bool) (s : GoString) (h : ∀ e ∈ go.runes s, p e.2 = false) :
    indexPred p s = -1 := by
  unfold indexPred
  rw [List.find?_eq_none.2 (fun e he => by simp [h e he])]

/-- `-1` exactly when no rune of `s` satisfies `p`. -/
theorem indexPred_neg_iff (p : w32 → Bool) (s : GoString) :
    indexPred p s = -1 ↔ ∀ e ∈ go.runes s, p e.2 = false := by
  refine ⟨fun h e he => ?_, indexPred_eq_neg p s⟩
  unfold indexPred at h
  split at h
  · omega
  · rename_i hn
    simpa using List.find?_eq_none.1 hn e he

/-- The index is `-1` or that of a byte of `s`. -/
theorem indexPred_bounds (p : w32 → Bool) (s : GoString) :
    -1 ≤ indexPred p s ∧ (0 ≤ indexPred p s → indexPred p s < s.length) := by
  unfold indexPred
  split
  · rename_i e he
    have := (go.runes_mem s e (List.mem_of_find?_eq_some he)).1
    omega
  · omega

end strings

end Perennial
