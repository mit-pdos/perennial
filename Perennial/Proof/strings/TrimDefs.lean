/-
What `strings.TrimSpace`, `TrimFunc`, `TrimLeftFunc`, `TrimRightFunc` and `lastIndexFunc` return, and
lemmas about it.
-/
module

public import Perennial.Proof.strings.IndexFuncDefs
public import Perennial.Proof.unicode.utf8.DecodeLast

@[expose] public section

noncomputable section

namespace Perennial

namespace strings

/-- The byte index of the last rune of `s` (as a range loop decodes it) satisfying `p`, or `-1`. -/
def lastIndexPred (p : w32 → Bool) (s : GoString) : Int :=
  match (go.runes s).reverse.find? (fun e => p e.2) with
  | some e => (e.1 : Int)
  | none => -1

/-- `s` without its leading runes satisfying `p`: from its first rune not satisfying `p` on. -/
def trimLeftPred (p : w32 → Bool) (s : GoString) : GoString :=
  match (go.runes s).find? (fun e => !p e.2) with
  | some e => s.drop e.1
  | none => []

/-- `s` without its trailing runes satisfying `p`: up to the end of its last rune not satisfying
`p`. -/
def trimRightPred (p : w32 → Bool) (s : GoString) : GoString :=
  match (go.runes s).reverse.find? (fun e => !p e.2) with
  | some e => s.take (go.decodeRune s e.1).2
  | none => []

/-- `s` without its leading and trailing runes satisfying `p`. -/
def trimPred (p : w32 → Bool) (s : GoString) : GoString := trimRightPred p (trimLeftPred p s)

/-- `s` without its leading and trailing white space (`unicode.isSpace`). -/
def trimSpace (s : GoString) : GoString := trimPred unicode.isSpace s

/-- The index is `-1` or that of a byte of `s`. -/
theorem lastIndexPred_bounds (p : w32 → Bool) (s : GoString) :
    -1 ≤ lastIndexPred p s ∧ (0 ≤ lastIndexPred p s → lastIndexPred p s < s.length) := by
  unfold lastIndexPred
  split
  · rename_i e he
    have := (go.runes_mem s e (List.mem_reverse.1 (List.mem_of_find?_eq_some he))).1
    omega
  · omega

/-- By the last rune. -/
theorem lastIndexPred_last (p : w32 → Bool) (s : GoString) (m : Nat) (r : w32)
    (h : go.runes s = go.runes (s.take m) ++ [(m, r)]) :
    lastIndexPred p s = if p r then (m : Int) else lastIndexPred p (s.take m) := by
  unfold lastIndexPred
  rw [h, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  cases hp : p r <;> simp

theorem trimLeftPred_eq (p : w32 → Bool) (s : GoString) :
    trimLeftPred p s = if indexPred (fun r => p r == false) s = -1 then []
      else s.drop (indexPred (fun r => p r == false) s).toNat := by
  unfold trimLeftPred indexPred
  have e : (fun e : Nat × w32 => !p e.2) = fun e => p e.2 == false := by
    funext e; cases p e.2 <;> rfl
  rw [e]
  cases (go.runes s).find? (fun e => p e.2 == false) with
  | none => simp
  | some e => simp only; rw [ite_eq_right (by omega), Int.toNat_natCast]

theorem trimRightPred_eq (p : w32 → Bool) (s : GoString) :
    trimRightPred p s = if 0 ≤ lastIndexPred (fun r => p r == false) s then
      s.take (go.decodeRune s (lastIndexPred (fun r => p r == false) s).toNat).2 else [] := by
  unfold trimRightPred lastIndexPred
  have e : (fun e : Nat × w32 => !p e.2) = fun e => p e.2 == false := by
    funext e; cases p e.2 <;> rfl
  rw [e]
  cases (go.runes s).reverse.find? (fun e => p e.2 == false) with
  | none => simp
  | some e => simp only; rw [ite_eq_left (by omega), Int.toNat_natCast]

theorem trimLeftPred_nil (p : w32 → Bool) : trimLeftPred p [] = [] := rfl
theorem trimRightPred_nil (p : w32 → Bool) : trimRightPred p [] = [] := rfl

/-- A leading ASCII byte: dropped if it satisfies `p`, else nothing is. -/
theorem trimLeftPred_cons_ascii (p : w32 → Bool) (b : w8) (s : GoString) (hb : b.toNat < 128) :
    trimLeftPred p (b :: s) = if p (W32 (uint.Z b)) then trimLeftPred p s else b :: s := by
  unfold trimLeftPred
  rw [go.runes_cons_ascii b s hb, List.find?_cons]
  cases hp : p (W32 (uint.Z b))
  · simp
  · simp only [Bool.not_true, ↓reduceIte, List.find?_map]
    have e : ((fun e : Nat × w32 => !p e.2) ∘ fun e : Nat × w32 => (e.1 + 1, e.2)) = fun e => !p e.2 := rfl
    rw [e]
    cases (go.runes s).find? (fun e => !p e.2) <;> simp

/-- A trailing ASCII byte: dropped if it satisfies `p`, else nothing is. -/
theorem trimRightPred_concat_ascii (p : w32 → Bool) (s : GoString) (b : w8) (hb : b.toNat < 128) :
    trimRightPred p (s ++ [b]) = if p (W32 (uint.Z b)) then trimRightPred p s else s ++ [b] := by
  unfold trimRightPred
  rw [go.runes_concat_ascii s b hb, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.find?_cons]
  have hm : s.length < (s ++ [b]).length := by simp
  have hbe : (s ++ [b])[s.length]? = some b := by simp
  have hbZ : uint.Z b < 0x80 := by simp only [uint.Z]; omega
  cases hp : p (W32 (uint.Z b))
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [go.decodeRune_ascii _ _ b hbe hbZ]
    exact List.take_of_length_le (by simp)
  · simp only [Bool.not_true, ↓reduceIte]
    cases he : (go.runes s).reverse.find? (fun e => !p e.2) with
    | none => rfl
    | some e =>
      simp only
      have hk := (go.runes_mem s e (List.mem_reverse.1 (List.mem_of_find?_eq_some he))).1
      -- the rune at `e.1` ends before `b`, which is no continuation byte
      have hle : (go.decodeRune (s ++ [b]) e.1).2 ≤ s.length := by
        rcases Nat.lt_or_ge s.length (go.decodeRune (s ++ [b]) e.1).2 with h | h
        · obtain ⟨c, hc, h'⟩ := (go.decodeRune_multi_bytes (s ++ [b]) e.1 (by omega) (by omega)).2.2
            s.length hk h
          rw [hbe] at hc; cases hc; unfold unicode.utf8.isCont at h'; omega
        · exact h
      have := go.decodeRune_take (s ++ [b]) e.1 s.length hk (by omega) hle
      rw [List.take_left' rfl] at this
      rw [this, List.take_append_of_le_length hle]

/-- **`TrimSpace` of a string whose first and last bytes are ASCII and not white space is the
string.** -/
theorem trimSpace_eq_self (s : GoString)
    (h1 : ∀ b, s.head? = some b → uint.Z b < 0x80 ∧ isAsciiSpace b = false)
    (h2 : ∀ b, s.getLast? = some b → uint.Z b < 0x80 ∧ isAsciiSpace b = false) :
    trimSpace s = s := by
  match s with
  | [] => rfl
  | b :: t =>
    have hb := h1 b rfl
    unfold trimSpace trimPred
    rw [trimLeftPred_cons_ascii _ _ _ (by have := hb.1; simp only [uint.Z] at this; omega),
      isSpace_ascii b hb.1, hb.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨u, c, hc⟩ : ∃ u c, b :: t = u ++ [c] :=
      ⟨(b :: t).dropLast, (b :: t).getLast (by simp), (List.dropLast_concat_getLast _).symm⟩
    rw [hc] at h2 ⊢
    have hc := h2 c (by simp)
    rw [trimRightPred_concat_ascii _ _ _ (by have := hc.1; simp only [uint.Z] at this; omega),
      isSpace_ascii c hc.1, hc.2]
    simp

/-! The definitions on examples: what Go 1.26.11 returns for the same calls. U+0085 is `C2 85`,
U+00A0 `C2 A0`, U+3000 `E3 80 80`; `E2 84` and a lone `85` or `80` are invalid. -/

private def spaceOrErr (r : w32) : Bool := (r == go.runeError).or (unicode.isSpace r)

example : trimSpace [] = [] := by decide
example : trimRightPred spaceOrErr [] = [] := by decide
example : trimSpace [W8 32] = [] := by decide
example : trimRightPred spaceOrErr [W8 32] = [] := by decide
example : (go.runes [W8 32]).getLast? = some (0, W32 32) := by decide
example : trimSpace [W8 32, W8 9, W8 10, W8 11, W8 12, W8 13, W8 32] = [] := by decide
example : trimRightPred spaceOrErr [W8 32, W8 9, W8 10, W8 11, W8 12, W8 13, W8 32] =
    [] := by decide
example : (go.runes [W8 32, W8 9, W8 10, W8 11, W8 12, W8 13, W8 32]).getLast? = some (6, W32 32) := by decide
example : trimSpace [W8 97] = [W8 97] := by decide
example : trimRightPred spaceOrErr [W8 97] = [W8 97] := by decide
example : (go.runes [W8 97]).getLast? = some (0, W32 97) := by decide
example : trimSpace [W8 32, W8 32, W8 97, W8 32, W8 98, W8 32, W8 32] = [W8 97, W8 32, W8 98] := by decide
example : trimRightPred spaceOrErr [W8 32, W8 32, W8 97, W8 32, W8 98, W8 32, W8 32] =
    [W8 32, W8 32, W8 97, W8 32, W8 98] := by decide
example : (go.runes [W8 32, W8 32, W8 97, W8 32, W8 98, W8 32, W8 32]).getLast? = some (6, W32 32) := by decide
example : trimSpace [W8 97, W8 194, W8 160] = [W8 97] := by decide
example : trimRightPred spaceOrErr [W8 97, W8 194, W8 160] = [W8 97] := by decide
example : (go.runes [W8 97, W8 194, W8 160]).getLast? = some (1, W32 160) := by decide
example : trimSpace [W8 194, W8 133, W8 32, W8 97, W8 32, W8 227, W8 128, W8 128] = [W8 97] := by decide
example : trimRightPred spaceOrErr [W8 194, W8 133, W8 32, W8 97, W8 32, W8 227, W8 128, W8 128] =
    [W8 194, W8 133, W8 32, W8 97] := by decide
example : (go.runes [W8 194, W8 133, W8 32, W8 97, W8 32, W8 227, W8 128, W8 128]).getLast? = some (5, W32 12288) := by decide
example : trimSpace [W8 227, W8 128, W8 128, W8 194, W8 160] = [] := by decide
example : trimRightPred spaceOrErr [W8 227, W8 128, W8 128, W8 194, W8 160] = [] := by decide
example : (go.runes [W8 227, W8 128, W8 128, W8 194, W8 160]).getLast? = some (3, W32 160) := by decide
example : trimSpace [W8 32, W8 195, W8 169, W8 32] = [W8 195, W8 169] := by decide
example : trimRightPred spaceOrErr [W8 32, W8 195, W8 169, W8 32] =
    [W8 32, W8 195, W8 169] := by decide
example : (go.runes [W8 32, W8 195, W8 169, W8 32]).getLast? = some (3, W32 32) := by decide
example : trimSpace [W8 226, W8 132] = [W8 226, W8 132] := by decide
example : trimRightPred spaceOrErr [W8 226, W8 132] = [] := by decide
example : (go.runes [W8 226, W8 132]).getLast? = some (1, W32 65533) := by decide
example : trimSpace [W8 32, W8 226, W8 132, W8 32] = [W8 226, W8 132] := by decide
example : trimRightPred spaceOrErr [W8 32, W8 226, W8 132, W8 32] = [] := by decide
example : (go.runes [W8 32, W8 226, W8 132, W8 32]).getLast? = some (3, W32 32) := by decide
example : trimSpace [W8 97, W8 133] = [W8 97, W8 133] := by decide
example : trimRightPred spaceOrErr [W8 97, W8 133] = [W8 97] := by decide
example : (go.runes [W8 97, W8 133]).getLast? = some (1, W32 65533) := by decide
example : trimSpace [W8 128, W8 32, W8 97] = [W8 128, W8 32, W8 97] := by decide
example : trimRightPred spaceOrErr [W8 128, W8 32, W8 97] = [W8 128, W8 32, W8 97] := by decide
example : (go.runes [W8 128, W8 32, W8 97]).getLast? = some (2, W32 97) := by decide
example : trimSpace [W8 128, W8 128, W8 128, W8 128, W8 128, W8 32] = [W8 128, W8 128, W8 128, W8 128, W8 128] := by decide
example : trimRightPred spaceOrErr [W8 128, W8 128, W8 128, W8 128, W8 128, W8 32] =
    [] := by decide
example : (go.runes [W8 128, W8 128, W8 128, W8 128, W8 128, W8 32]).getLast? = some (5, W32 32) := by decide
example : trimSpace [W8 240, W8 159, W8 152, W8 128, W8 32] = [W8 240, W8 159, W8 152, W8 128] := by decide
example : trimRightPred spaceOrErr [W8 240, W8 159, W8 152, W8 128, W8 32] =
    [W8 240, W8 159, W8 152, W8 128] := by decide
example : (go.runes [W8 240, W8 159, W8 152, W8 128, W8 32]).getLast? = some (4, W32 32) := by decide
example : trimSpace [W8 32, W8 194] = [W8 194] := by decide
example : trimRightPred spaceOrErr [W8 32, W8 194] = [] := by decide
example : (go.runes [W8 32, W8 194]).getLast? = some (1, W32 65533) := by decide

end strings

end Perennial
