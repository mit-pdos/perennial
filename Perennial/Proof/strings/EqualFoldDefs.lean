/-
What `strings.EqualFold` computes: equality of two strings, read as UTF-8, under Unicode simple
case folding.
-/
module

public import Perennial.Proof.unicode.Orbit
public import Perennial.Proof.unicode.utf8.Decode

@[expose] public section

namespace Perennial

namespace strings

/-- The runes of `s` as a range loop over it decodes them (an invalid UTF-8 sequence is one
`U+FFFD` per byte). -/
def runeValues (s : GoString) : List w32 := (go.runes s).map Prod.snd

/-- `s` and `t` are equal under Unicode simple case folding: as many runes, and each rune of `s`
equivalent to the rune of `t` at its position (`unicode.foldEquiv`). -/
def equalFold (s t : GoString) : Prop :=
  List.Forall₂ unicode.foldEquiv (runeValues s) (runeValues t)

/-- Decoding from byte `k + j` of `s` is decoding from byte `j` of `s.drop k`. -/
theorem decodeRune_drop (s : GoString) (k j : Nat) :
    go.decodeRune s (k + j) = ((go.decodeRune (s.drop k) j).1, k + (go.decodeRune (s.drop k) j).2) := by
  have e : (s.drop k).drop j = s.drop (k + j) := by rw [List.drop_drop]
  unfold go.decodeRune
  rewrite [e]
  dsimp only
  by_cases hb : uint.Z ((List.drop (k + j) s).getD 0 0) < 128
  · rewrite [ite_eq_left hb, ite_eq_left hb, Nat.add_assoc]; rfl
  · rewrite [ite_eq_right hb, ite_eq_right hb, Nat.add_assoc]; rfl

theorem runesFrom_drop (s : GoString) (fuel k j : Nat) :
    (go.runesFrom s fuel (k + j)).map Prod.snd = (go.runesFrom (s.drop k) fuel j).map Prod.snd := by
  induction fuel generalizing j with
  | zero => rfl
  | succ f ih =>
    simp only [go.runesFrom, List.length_drop]
    by_cases hk : k + j < s.length
    · rw [ite_eq_left hk, ite_eq_left (by omega), decodeRune_drop s k j]
      simp only [List.map_cons, ih]
    · rw [ite_eq_right hk, ite_eq_right (by omega)]

set_option maxRecDepth 100000 in
/-- The runes of a non-empty string: its first rune, then the runes of the rest. -/
theorem runeValues_cons (s : GoString) (hs : s ≠ []) :
    runeValues s = (go.decodeRune s 0).1 :: runeValues (s.drop (go.decodeRune s 0).2) := by
  have hlen : 0 < s.length := List.length_pos_iff.2 hs
  have h := go.runesFrom_cons s 0 hlen
  rewrite [Nat.sub_zero] at h
  unfold runeValues go.runes
  rewrite [h, List.map_cons]
  refine congrArg (List.cons _) ?_
  have h2 := runesFrom_drop s (s.length - (go.decodeRune s 0).2) (go.decodeRune s 0).2 0
  rewrite [Nat.add_zero] at h2
  rewrite [h2, List.length_drop]
  rfl

theorem runeValues_nil : runeValues [] = [] := rfl

theorem runeValues_ascii_cons (b : w8) (t : GoString) (h : b.toNat < 128) :
    runeValues (b :: t) = W32 (uint.Z b) :: runeValues t := by
  rewrite [runeValues_cons _ (List.cons_ne_nil _ _), unicode.utf8.decodeRune_ascii b t h]
  rfl

theorem runeValues_append_ascii (p q : GoString) (h : ∀ b ∈ p, b.toNat < 128) :
    runeValues (p ++ q) = p.map (fun b => W32 (uint.Z b)) ++ runeValues q := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rewrite [List.cons_append, runeValues_ascii_cons b _ (h b (List.mem_cons_self ..)),
      ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]
    rfl

theorem runeValues_eq_nil_iff (s : GoString) : runeValues s = [] ↔ s = [] := by
  constructor
  · intro h
    cases s with
    | nil => rfl
    | cons b t =>
      rewrite [runeValues_cons _ (List.cons_ne_nil _ _)] at h
      exact absurd h (List.cons_ne_nil _ _)
  · rintro rfl; rfl

set_option maxRecDepth 100000 in
theorem runesFrom_nonneg (s : GoString) (fuel k : Nat) :
    ∀ e ∈ go.runesFrom s fuel k, 0 ≤ sint.Z e.2 := by
  induction fuel generalizing k with
  | zero => intro e he; simp [go.runesFrom] at he
  | succ f ih =>
    intro e he
    unfold go.runesFrom at he
    split at he
    · rcases List.mem_cons.1 he with rfl | he
      · show 0 ≤ sint.Z (go.decodeRune s k).1
        unfold go.decodeRune
        dsimp only
        split
        · word
        · rcases go.decodeMulti_fst (s.drop k) with h | h
          · show 0 ≤ sint.Z (go.decodeMulti (s.drop k)).1
            rw [h, go.runeError_sint]; omega
          · show 0 ≤ sint.Z (go.decodeMulti (s.drop k)).1
            omega
      · exact ih _ e he
    · simp at he

theorem runeValues_nonneg (s : GoString) : ∀ r ∈ runeValues s, 0 ≤ sint.Z r := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  exact runesFrom_nonneg s _ _ e he

theorem forall₂_append_iff {α β} (R : α → β → Prop) (A B : List α) (A' B' : List β)
    (h : A.length = A'.length) :
    List.Forall₂ R (A ++ B) (A' ++ B') ↔ List.Forall₂ R A A' ∧ List.Forall₂ R B B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => simp
    | cons _ _ => simp at h
  | cons a A ih =>
    cases A' with
    | nil => simp at h
    | cons a' A' =>
      simp only [List.cons_append, List.forall₂_cons, List.length_cons] at h ⊢
      rw [ih A' (by omega), and_assoc]

/-- The first `i` bytes of `s` and `t` are ASCII and equal under folding, byte by byte. -/
def asciiFoldPrefix (s t : GoString) (i : Nat) : Prop :=
  i ≤ s.length ∧ i ≤ t.length ∧ ∀ j a b, j < i → s[j]? = some a → t[j]? = some b →
    a.toNat < 128 ∧ b.toNat < 128 ∧ unicode.foldEquiv (W32 (uint.Z a)) (W32 (uint.Z b))

theorem asciiFoldPrefix_zero (s t : GoString) : asciiFoldPrefix s t 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem asciiFoldPrefix_succ (s t : GoString) (i : Nat) (a b : w8) (h : asciiFoldPrefix s t i)
    (ha : s[i]? = some a) (hb : t[i]? = some b) (ha' : a.toNat < 128) (hb' : b.toNat < 128)
    (hf : unicode.foldEquiv (W32 (uint.Z a)) (W32 (uint.Z b))) : asciiFoldPrefix s t (i + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := (List.getElem?_eq_some_iff.1 ha).1
  have := (List.getElem?_eq_some_iff.1 hb).1
  refine ⟨by omega, by omega, fun j a' b' hj ha2 hb2 => ?_⟩
  rcases Nat.lt_or_ge j i with hj' | hj'
  · exact h3 j a' b' hj' ha2 hb2
  · obtain rfl : j = i := by omega
    rw [ha] at ha2; rw [hb] at hb2
    cases ha2; cases hb2
    exact ⟨ha', hb', hf⟩

/-- The ASCII prefix's runes are its bytes. -/
theorem runeValues_take_drop (s : GoString) (i : Nat) (h : ∀ j a, j < i → s[j]? = some a → a.toNat < 128) :
    runeValues s = (s.take i).map (fun b => W32 (uint.Z b)) ++ runeValues (s.drop i) := by
  conv => lhs; rw [← List.take_append_drop i s]
  apply runeValues_append_ascii
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_take]
  have hjl : j < i := by simp at hj; omega
  exact h j _ hjl (List.getElem?_eq_getElem _)

theorem forall₂_of_getElem {α β} (R : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ j (h1 : j < l1.length) (h2 : j < l2.length), R l1[j] l2[j]) → List.Forall₂ R l1 l2
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, h, hR => by
    refine List.Forall₂.cons (hR 0 (by simp) (by simp)) (forall₂_of_getElem R l1 l2 (by simpa using h)
      (fun j h1 h2 => hR (j + 1) (by simpa using h1) (by simpa using h2)))

theorem equalFold_ascii_prefix (s t : GoString) (i : Nat) (h : asciiFoldPrefix s t i) :
    equalFold s t ↔ equalFold (s.drop i) (t.drop i) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ j a, j < i → s[j]? = some a → a.toNat < 128 := fun j a hj ha =>
    (h3 j a t[j] hj ha (List.getElem?_eq_getElem (by omega))).1
  have ht : ∀ j b, j < i → t[j]? = some b → b.toNat < 128 := fun j b hj hb =>
    (h3 j s[j] b hj (List.getElem?_eq_getElem (by omega)) hb).2.1
  unfold equalFold
  rw [runeValues_take_drop s i hs, runeValues_take_drop t i ht,
    forall₂_append_iff _ _ _ _ _ (by simp; omega)]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨forall₂_of_getElem _ _ _ (by simp; omega) (fun j hj1 hj2 => ?_), h⟩
    simp only [List.getElem_map, List.getElem_take]
    simp only [List.length_map, List.length_take] at hj1
    exact (h3 j _ _ (by omega) (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)).2.2

/-! Go's comparison of two runes `lo < hi` in `EqualFold`. -/

theorem foldEquiv_symm_iff (a b : w32) : unicode.foldEquiv a b ↔ unicode.foldEquiv b a :=
  ⟨unicode.foldEquiv_symm, unicode.foldEquiv_symm⟩

/-- Two ASCII bytes: Go's ASCII case rule. -/
theorem byte_fold_iff (lo hi : w8) (hlt : lo.toNat < hi.toNat) (hhi : hi.toNat < 128) :
    (65 ≤ lo.toNat ∧ lo.toNat ≤ 90 ∧ hi = lo + W8 97 - W8 65) ↔
      unicode.foldEquiv (W32 (uint.Z lo)) (W32 (uint.Z hi)) := by
  rw [← unicode.foldEquiv_ascii _ _ (by word) (by word) (by word)]
  have e1 : sint.Z (W32 (uint.Z lo)) = lo.toNat := by word
  have e2 : sint.Z (W32 (uint.Z hi)) = hi.toNat := by word
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2, rfl⟩; refine ⟨by omega, by omega, ?_⟩; word
  · rintro ⟨h1, h2, h3⟩; refine ⟨by omega, by omega, ?_⟩; word

/-- Two runes, the larger ASCII: Go's ASCII case rule. -/
theorem rune_ascii_fold_iff (lo hi : w32) (h0 : 0 ≤ sint.Z lo) (hlt : sint.Z lo < sint.Z hi)
    (hhi : sint.Z hi < 128) :
    (65 ≤ sint.Z lo ∧ sint.Z lo ≤ 90 ∧ hi = lo + W32 97 - W32 65) ↔ unicode.foldEquiv lo hi := by
  rw [← unicode.foldEquiv_ascii _ _ h0 hlt hhi]
  constructor
  · rintro ⟨h1, h2, rfl⟩; refine ⟨h1, h2, ?_⟩; word
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, ?_⟩; word

theorem or_lt_128 (a b : w8) : (a ||| b).toNat < 128 ↔ a.toNat < 128 ∧ b.toNat < 128 := by
  rw [BitVec.toNat_or]
  constructor
  · intro h; exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · rintro ⟨h1, h2⟩; exact Nat.or_lt_two_pow (n := 7) h1 h2

theorem not_equalFold_at (s t : GoString) (i : Nat) (a b : w8) (hpre : asciiFoldPrefix s t i)
    (ha : s[i]? = some a) (hb : t[i]? = some b) (ha' : a.toNat < 128) (hb' : b.toNat < 128)
    (hnf : ¬ unicode.foldEquiv (W32 (uint.Z a)) (W32 (uint.Z b))) : ¬ equalFold s t := by
  rw [equalFold_ascii_prefix s t i hpre]
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 ha).1,
    List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 hb).1]
  have e1 := (List.getElem?_eq_some_iff.1 ha).2
  have e2 := (List.getElem?_eq_some_iff.1 hb).2
  rw [e1, e2]
  unfold equalFold
  rw [runeValues_ascii_cons a _ ha', runeValues_ascii_cons b _ hb', List.forall₂_cons]
  exact fun h => hnf h.1

theorem equalFold_exhausted (s t : GoString) (n : Nat) (hpre : asciiFoldPrefix s t n)
    (hn : n = min s.length t.length) : equalFold s t ↔ s.length = t.length := by
  rw [equalFold_ascii_prefix s t n hpre]
  unfold equalFold
  rcases Nat.lt_trichotomy s.length t.length with h | h | h
  · rw [List.drop_eq_nil_of_le (by omega)]
    have hne : t.drop n ≠ [] := by simp; omega
    rw [show runeValues [] = [] from rfl]
    constructor
    · intro hf
      have := hf.length_eq
      rw [List.length_nil, eq_comm, List.length_eq_zero_iff, runeValues_eq_nil_iff] at this
      exact absurd this hne
    · intro; omega
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    exact ⟨fun _ => h, fun _ => List.Forall₂.nil⟩
  · rw [List.drop_eq_nil_of_le (show t.length ≤ n by omega)]
    have hne : s.drop n ≠ [] := by simp; omega
    rw [show runeValues [] = [] from rfl]
    constructor
    · intro hf
      have := hf.length_eq
      rw [List.length_nil, List.length_eq_zero_iff, runeValues_eq_nil_iff] at this
      exact absurd this hne
    · intro; omega

/-! The second loop of `EqualFold`: the runes of `s` against those of `t`, one by one. -/

theorem forall₂_take_succ {α β} (R : α → β → Prop) (rs : List α) (pre : List β) (j : Nat) (a : α)
    (b : β) (h : List.Forall₂ R (rs.take j) pre) (ha : rs[j]? = some a) (hab : R a b) :
    List.Forall₂ R (rs.take (j + 1)) (pre ++ [b]) := by
  rw [List.take_add_one, ha, Option.toList_some]
  have hl : (rs.take j).length = pre.length := h.length_eq
  exact (forall₂_append_iff R _ _ _ _ hl).2 ⟨h, List.Forall₂.cons hab List.Forall₂.nil⟩

theorem not_forall₂_at {α β} (R : α → β → Prop) (rs : List α) (pre rest : List β) (j : Nat) (a : α)
    (b : β) (hj : pre.length = j) (ha : rs[j]? = some a) (hab : ¬ R a b) :
    ¬ List.Forall₂ R rs (pre ++ b :: rest) := by
  intro h
  have hlen : j < rs.length := (List.getElem?_eq_some_iff.1 ha).1
  have h2 := (forall₂_append_iff R (rs.take j) (rs.drop j) pre (b :: rest)
    (by simp; omega)).1 (by rwa [List.take_append_drop])
  rw [List.drop_eq_getElem_cons hlen, (List.getElem?_eq_some_iff.1 ha).2] at h2
  exact hab (List.forall₂_cons.1 h2.2).1

theorem not_forall₂_short {α β} (R : α → β → Prop) (rs : List α) (pre : List β) (j : Nat)
    (hj : pre.length = j) (hlt : j < rs.length) : ¬ List.Forall₂ R rs pre := by
  intro h; have := h.length_eq; omega

theorem forall₂_end_iff {α β} (R : α → β → Prop) (rs : List α) (pre rest : List β)
    (h : List.Forall₂ R rs pre) : List.Forall₂ R rs (pre ++ rest) ↔ rest = [] := by
  constructor
  · intro h2
    have := h.length_eq; have := h2.length_eq
    simp at this; exact List.length_eq_zero_iff.1 (by omega)
  · rintro rfl; rwa [List.append_nil]

theorem runeValues_getElem? (s : GoString) (j k : Nat) (r : w32) (h : (go.runes s)[j]? = some (k, r)) :
    (runeValues s)[j]? = some r := by
  unfold runeValues; rw [List.getElem?_map, h]; rfl

theorem runeValues_length (s : GoString) : (runeValues s).length = (go.runes s).length := by
  unfold runeValues; simp

theorem foldIter_succ' (k : Nat) (r : w32) :
    unicode.foldIter (k + 1) r = unicode.simpleFoldOf (unicode.foldIter k r) := by
  rw [Nat.add_comm, unicode.foldIter_add]; rfl

theorem foldIter_one (r : w32) : unicode.foldIter 1 r = unicode.simpleFoldOf r := rfl

end strings

end Perennial
