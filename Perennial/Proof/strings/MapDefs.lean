/-
What `strings.Map` returns for a mapping that computes a pure function, and lemmas about it.
-/
module

public import Perennial.Proof.strings.Base
public import Perennial.Proof.unicode.utf8.Encode

@[expose] public section

noncomputable section

namespace Perennial

namespace strings

/-- What `strings.Map(m, s)` returns for an `m` that computes `f` (never negative: `Map` drops a rune mapped to a negative
value): the runes of `s`, as a range loop decodes them, each mapped by `f` and encoded (`go.runeString`: `U+FFFD` for a value
that is not a code point). A byte of `s` that is not part of a valid sequence is the rune `U+FFFD`, so its image is three
bytes even if `f` leaves `U+FFFD` alone. -/
def mapRunes (f : w32 → w32) (s : GoString) : GoString :=
  (go.runes s).flatMap fun e => go.runeString (sint.Z (f e.2))

/-- `f` leaves the rune at byte `k` of `s` alone, and its encoding is the bytes it was decoded from (not an invalid
sequence). -/
def runeKept (f : w32 → w32) (s : GoString) (e : Nat × w32) : Prop :=
  f e.2 = e.2 ∧ ¬ ((go.decodeRune s e.1).1 = go.runeError ∧ (go.decodeRune s e.1).2 = e.1 + 1)

/-- The rune values from byte `k + j` of `s` on are those of `s.drop k` from byte `j` on. -/
private theorem runesFrom_drop (s : GoString) (k : Nat) :
    ∀ (n j : Nat), s.length - (k + j) = n → k ≤ s.length →
      (go.runesFrom (s.drop k) ((s.drop k).length - j) j).map Prod.snd =
        (go.runesFrom s (s.length - (k + j)) (k + j)).map Prod.snd := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j hn hk
    have hl : (s.drop k).length = s.length - k := List.length_drop
    by_cases hj : k + j < s.length
    · have hd : go.decodeRune (s.drop k) j =
          ((go.decodeRune s (k + j)).1, (go.decodeRune s (k + j)).2 - k) := by
        rw [go.decodeRune_drop (s.drop k) j, go.decodeRune_drop s (k + j), List.drop_drop]
        simp only [Prod.mk.injEq, _root_.true_and]
        omega
      have hs := go.decodeRune_snd s (k + j) hj
      rw [go.runesFrom_cons (s.drop k) j (by omega), go.runesFrom_cons s (k + j) hj, hd]
      simp only [List.map_cons, List.cons.injEq, _root_.true_and]
      have := ih (s.length - (k + ((go.decodeRune s (k + j)).2 - k))) (by omega)
        ((go.decodeRune s (k + j)).2 - k) rfl hk
      rw [this, show k + ((go.decodeRune s (k + j)).2 - k) = (go.decodeRune s (k + j)).2 by omega]
    · rw [go.runesFrom_end _ _ (by omega), go.runesFrom_end _ _ (by omega)]

/-- `mapRunes` of the rest of a string. -/
theorem mapRunes_drop (f : w32 → w32) (s : GoString) (k : Nat) (hk : k ≤ s.length) :
    mapRunes f (s.drop k) = (go.runesFrom s (s.length - k) k).flatMap fun e => go.runeString (sint.Z (f e.2)) := by
  have h := runesFrom_drop s k _ 0 rfl hk
  have e : ∀ l : List (Nat × w32), (l.flatMap fun e => go.runeString (sint.Z (f e.2))) =
      (l.map Prod.snd).flatMap fun r => go.runeString (sint.Z (f r)) := fun l => by
    rw [List.flatMap_map]
  rw [mapRunes, e, e]
  exact congrArg (fun l : List w32 => l.flatMap fun r => go.runeString (sint.Z (f r))) h

private theorem kept_enc {f : w32 → w32} {s : GoString} {k : Nat} (hk : k < s.length)
    (h : runeKept f s (k, (go.decodeRune s k).1)) :
    go.runeString (sint.Z (f (go.decodeRune s k).1)) = (s.drop k).take ((go.decodeRune s k).2 - k) := by
  simp only [runeKept] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1]
  exact unicode.utf8.runeString_decodeRune s k hk h2

/-- Up to the first rune that `f` changes, `mapRunes f` copies. -/
private theorem runesFrom_kept (f : w32 → w32) (s : GoString) :
    ∀ (j k0 : Nat), k0 ≤ s.length → ∀ (k : Nat) (r : w32),
      (go.runesFrom s (s.length - k0) k0)[j]? = some (k, r) →
      (∀ e ∈ (go.runesFrom s (s.length - k0) k0).take j, runeKept f s e) →
      k0 ≤ k ∧ k < s.length ∧ r = (go.decodeRune s k).1 ∧
        ((go.runesFrom s (s.length - k0) k0).flatMap fun e => go.runeString (sint.Z (f e.2))) =
          (s.drop k0).take (k - k0) ++ ((go.runesFrom s (s.length - k) k).flatMap fun e => go.runeString (sint.Z (f e.2))) := by
  intro j
  induction j with
  | zero =>
    intro k0 hk0 k r hj _
    by_cases hlt : k0 < s.length
    · rw [go.runesFrom_cons s k0 hlt] at hj
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      refine ⟨Nat.le_refl _, hlt, rfl, ?_⟩
      rw [Nat.sub_self, List.take_zero, List.nil_append]
    · rw [go.runesFrom_end s k0 (by omega)] at hj; simp at hj
  | succ j ih =>
    intro k0 hk0 k r hj hkept
    by_cases hlt : k0 < s.length
    · have hs := go.decodeRune_snd s k0 hlt
      rw [go.runesFrom_cons s k0 hlt] at hj hkept ⊢
      rw [List.getElem?_cons_succ] at hj
      rw [List.take_succ_cons] at hkept
      obtain ⟨h1, h2, h3, h4⟩ := ih _ hs.2 k r hj (fun e he => hkept e (List.mem_cons_of_mem _ he))
      refine ⟨by omega, h2, h3, ?_⟩
      rw [List.flatMap_cons, h4, kept_enc hlt (hkept _ List.mem_cons_self), ← List.append_assoc]
      refine congrArg (· ++ _) ?_
      rw [show k - k0 = ((go.decodeRune s k0).2 - k0) + (k - (go.decodeRune s k0).2) by omega, List.take_add,
        List.drop_drop, show k0 + ((go.decodeRune s k0).2 - k0) = (go.decodeRune s k0).2 by omega]
    · rw [go.runesFrom_end s k0 (by omega)] at hj; simp at hj

/-- **The first rune that `f` changes**: `mapRunes f s` is the bytes before it, its image, and the rest mapped. -/
theorem mapRunes_split (f : w32 → w32) (s : GoString) (j k : Nat) (r : w32) (hj : (go.runes s)[j]? = some (k, r))
    (hkept : ∀ e ∈ (go.runes s).take j, runeKept f s e) :
    k < s.length ∧ r = (go.decodeRune s k).1 ∧
      mapRunes f s = s.take k ++ go.runeString (sint.Z (f r)) ++ mapRunes f (s.drop (go.decodeRune s k).2) := by
  obtain ⟨-, h2, h3, h4⟩ := runesFrom_kept f s j 0 (Nat.zero_le _) k r hj hkept
  refine ⟨h2, h3, ?_⟩
  have hs := go.decodeRune_snd s k h2
  rw [mapRunes_drop f s _ hs.2, List.append_assoc]
  have h5 : mapRunes f s = _ := h4
  rw [h5, go.runesFrom_cons s k h2, List.flatMap_cons, h3]
  simp

/-- `mapRunes f` of a non-empty string: the image of its first rune, then the rest mapped. -/
theorem mapRunes_cons (f : w32 → w32) (s : GoString) (hs : s ≠ []) :
    mapRunes f s = go.runeString (sint.Z (f (go.decodeRune s 0).1)) ++ mapRunes f (s.drop (go.decodeRune s 0).2) := by
  have hl : 0 < s.length := List.length_pos_iff.2 hs
  have h0 : (go.runes s)[0]? = some (0, (go.decodeRune s 0).1) := by
    show (go.runesFrom s (s.length - 0) 0)[0]? = _
    rw [go.runesFrom_cons s 0 hl]; rfl
  have h := (mapRunes_split f s 0 0 _ h0 (by simp)).2.2
  rw [List.take_zero, List.nil_append] at h
  exact h

/-- `mapRunes f` of a string that `f` does not change. -/
theorem mapRunes_kept (f : w32 → w32) (s : GoString) (hkept : ∀ e ∈ go.runes s, runeKept f s e) : mapRunes f s = s := by
  suffices ∀ n k, s.length - k = n → k ≤ s.length → (∀ e ∈ go.runesFrom s (s.length - k) k, runeKept f s e) →
      ((go.runesFrom s (s.length - k) k).flatMap fun e => go.runeString (sint.Z (f e.2))) = s.drop k from
    this _ 0 rfl (Nat.zero_le _) hkept
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k hn hk h
    by_cases hlt : k < s.length
    · have hs := go.decodeRune_snd s k hlt
      rw [go.runesFrom_cons s k hlt] at h ⊢
      rw [List.flatMap_cons, kept_enc hlt (h _ List.mem_cons_self),
        ih (s.length - (go.decodeRune s k).2) (by omega) _ rfl hs.2 (fun e he => h e (List.mem_cons_of_mem _ he))]
      have := (List.take_append_drop ((go.decodeRune s k).2 - k) (s.drop k)).symm
      rw [List.drop_drop, show k + ((go.decodeRune s k).2 - k) = (go.decodeRune s k).2 by omega] at this
      exact this.symm
    · rw [go.runesFrom_end s k (by omega), List.drop_of_length_le (by omega)]; rfl

/-- `mapRunes f` up to and including the first rune that `f` changes: not empty. -/
theorem mapRunes_prefix_ne_nil (f : w32 → w32) (s : GoString) (k : Nat) (r : w32) :
    s.take k ++ go.runeString (sint.Z (f r)) ≠ [] := by
  intro h
  exact unicode.utf8.runeString_ne_nil _ (List.append_eq_nil_iff.1 h).2

/-- One more rune that `f` keeps. -/
theorem runeKept_succ {f : w32 → w32} {s : GoString} {j k : Nat} {r : w32} (hj : (go.runes s)[j]? = some (k, r))
    (hkept : ∀ e ∈ (go.runes s).take j, runeKept f s e) (h1 : f r = r)
    (h2 : ¬ (r = go.runeError ∧ (go.decodeRune s k).2 = k + 1)) :
    ∀ e ∈ (go.runes s).take (j + 1), runeKept f s e := by
  have hr : r = (go.decodeRune s k).1 := (go.runes_mem s _ (List.mem_of_getElem? hj)).2
  rw [List.take_add_one, hj]
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hkept e he
  · have he' : e = (k, r) := by simpa using he
    subst he'
    refine ⟨h1, fun h => h2 ⟨?_, h.2⟩⟩
    rw [hr]; exact h.1

/-- The width of a rune that is not `U+FFFD` is the length of its encoding. -/
theorem decodeRune_width (s : GoString) (k : Nat) (hk : k < s.length) (h : (go.decodeRune s k).1 ≠ go.runeError) :
    (go.decodeRune s k).2 = k + (go.runeString (sint.Z (go.decodeRune s k).1)).length := by
  have hs := go.decodeRune_snd s k hk
  rw [unicode.utf8.runeString_decodeRune s k hk (fun h' => h h'.1), List.length_take, List.length_drop]
  omega

/-- `mapRunes f` of an ASCII string, for an `f` that maps ASCII to ASCII as `g` does. -/
theorem mapRunes_ascii (f : w32 → w32) (g : w8 → w8)
    (hf : ∀ c : w8, c.toNat < 128 → f (W32 (uint.Z c)) = W32 (uint.Z (g c)) ∧ (g c).toNat < 128) :
    ∀ s : GoString, (∀ c ∈ s, c.toNat < 128) → mapRunes f s = s.map g := by
  intro s
  induction s with
  | nil => intro _; rfl
  | cons c s ih =>
    intro h
    have hc := h c List.mem_cons_self
    obtain ⟨h1, h2⟩ := hf c hc
    have ih' := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    unfold mapRunes at ih' ⊢
    rw [go.runes_cons_ascii c s hc, List.flatMap_cons, List.flatMap_map, List.map_cons, ih', h1,
      unicode.utf8.runeString_ascii _ (by word) (by word)]
    rw [show W8 (sint.Z (W32 (uint.Z (g c)))) = g c by word]
    rfl

/-- Every rune of a string is a code point. -/
theorem runes_valid (s : GoString) (e : Nat × w32) (he : e ∈ go.runes s) :
    0 ≤ sint.Z e.2 ∧ sint.Z e.2 < 0xD800 ∨ 0xDFFF < sint.Z e.2 ∧ sint.Z e.2 ≤ 0x10FFFF := by
  obtain ⟨h1, h2⟩ := go.runes_mem s e he
  rw [h2]
  exact unicode.utf8.decodeRune_valid s e.1 h1

end strings

end Perennial
