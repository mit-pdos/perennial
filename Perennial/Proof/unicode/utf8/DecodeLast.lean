/-
The last rune of a string: what `DecodeLastRuneInString`'s backward scan has to do with the runes a
range loop decodes forward (`go.runes`). `go.runes_last`: if a decoding at byte `m` ends the string
and no earlier one runs past `m`, the runes of `s` are those of `s.take m`, then the one at `m`.
-/
module

public import Perennial.Proof.unicode.utf8.Decode

@[expose] public section

namespace Perennial

namespace unicode.utf8

/-- `b` is a continuation byte (`!RuneStart(b)`). -/
def isCont (b : w8) : Prop := 128 ≤ b.toNat ∧ b.toNat ≤ 191

instance (b : w8) : Decidable (isCont b) := by unfold isCont; infer_instance

/-- The decoding of a non-empty string: one byte (itself if ASCII, else `U+FFFD`), or a sequence of
two to four bytes, not a continuation byte and then continuation bytes, whatever follows it. -/
theorem decodeRune_shape (b0 : w8) (t : GoString) :
    go.decodeRune (b0 :: t) 0 = (if b0.toNat < 128 then W32 (uint.Z b0) else go.runeError, 1) ∨
    ¬ isCont b0 ∧
      ((∃ b1 t', t = b1 :: t' ∧ isCont b1 ∧
          ∀ v, go.decodeRune (b0 :: b1 :: v) 0 = (rune2 b0 b1, 2)) ∨
        (∃ b1 b2 t', t = b1 :: b2 :: t' ∧ isCont b1 ∧ isCont b2 ∧
          ∀ v, go.decodeRune (b0 :: b1 :: b2 :: v) 0 = (rune3 b0 b1 b2, 3)) ∨
        (∃ b1 b2 b3 t', t = b1 :: b2 :: b3 :: t' ∧ isCont b1 ∧ isCont b2 ∧ isCont b3 ∧
          ∀ v, go.decodeRune (b0 :: b1 :: b2 :: b3 :: v) 0 = (rune4 b0 b1 b2 b3, 4))) := by
  by_cases h0 : b0.toNat < 128
  · left; rw [decodeRune_ascii b0 t h0, ite_eq_left h0]
  have hm : ∀ v, go.decodeRune (b0 :: v) 0 = go.decodeMulti (b0 :: v) :=
    fun v => decodeRune_multi b0 v (by omega)
  rw [ite_eq_right h0]
  by_cases h1 : b0.toNat < 194 ∨ 245 ≤ b0.toNat
  · left; rw [hm, decodeMulti_inv b0 t (by omega)]
  have hs : ¬ isCont b0 := by unfold isCont; omega
  by_cases h2 : b0.toNat ≤ 223
  · match t with
    | [] => left; rw [hm, decodeMulti_2_nil b0 ⟨by omega, h2⟩]
    | b1 :: t' =>
      by_cases hc : 128 ≤ b1.toNat ∧ b1.toNat ≤ 191
      · exact Or.inr ⟨hs, Or.inl ⟨b1, t', rfl, hc, fun v => by
          rw [hm, decodeMulti_2 _ _ _ ⟨by omega, h2⟩, ite_eq_left hc]⟩⟩
      · left; rw [hm, decodeMulti_2 _ _ _ ⟨by omega, h2⟩, ite_eq_right hc]
  by_cases h3 : b0.toNat ≤ 239
  · match t with
    | [] => left; rw [hm, decodeMulti_3_short b0 _ ⟨by omega, h3⟩ (by simp)]
    | [_] => left; rw [hm, decodeMulti_3_short b0 _ ⟨by omega, h3⟩ (by simp)]
    | b1 :: b2 :: t' =>
      by_cases hc : lo3 b0.toNat ≤ b1.toNat ∧ b1.toNat ≤ hi3 b0.toNat ∧ 128 ≤ b2.toNat ∧ b2.toNat ≤ 191
      · refine Or.inr ⟨hs, Or.inr (Or.inl ⟨b1, b2, t', rfl, ?_, hc.2.2, fun v => by
          rw [hm, decodeMulti_3 _ _ _ _ ⟨by omega, h3⟩, ite_eq_left hc]⟩)⟩
        have h := hc.1; have h' := hc.2.1
        unfold lo3 at h; unfold hi3 at h'; unfold isCont
        split at h <;> split at h' <;> omega
      · left; rw [hm, decodeMulti_3 _ _ _ _ ⟨by omega, h3⟩, ite_eq_right hc]
  · match t with
    | [] => left; rw [hm, decodeMulti_4_short b0 _ ⟨by omega, by omega⟩ (by simp)]
    | [_] => left; rw [hm, decodeMulti_4_short b0 _ ⟨by omega, by omega⟩ (by simp)]
    | [_, _] => left; rw [hm, decodeMulti_4_short b0 _ ⟨by omega, by omega⟩ (by simp)]
    | b1 :: b2 :: b3 :: t' =>
      by_cases hc : lo4 b0.toNat ≤ b1.toNat ∧ b1.toNat ≤ hi4 b0.toNat ∧ 128 ≤ b2.toNat ∧
          b2.toNat ≤ 191 ∧ 128 ≤ b3.toNat ∧ b3.toNat ≤ 191
      · refine Or.inr ⟨hs, Or.inr (Or.inr ⟨b1, b2, b3, t', rfl, ?_, ⟨hc.2.2.1, hc.2.2.2.1⟩,
          hc.2.2.2.2, fun v => by
          rw [hm, decodeMulti_4 _ _ _ _ _ ⟨by omega, by omega⟩, ite_eq_left hc]⟩)⟩
        have h := hc.1; have h' := hc.2.1
        unfold lo4 at h; unfold hi4 at h'; unfold isCont
        split at h <;> split at h' <;> omega
      · left; rw [hm, decodeMulti_4 _ _ _ _ _ ⟨by omega, by omega⟩, ite_eq_right hc]

end unicode.utf8

namespace go

open unicode.utf8

/-- The decoding at byte `k` is that of the string from byte `k` on. -/
theorem decodeRune_drop (s : GoString) (k : Nat) :
    decodeRune s k = ((decodeRune (s.drop k) 0).1, k + (decodeRune (s.drop k) 0).2) := by
  unfold decodeRune
  simp only [List.drop_zero]
  split <;> simp

/-- A decoding of more than one byte starts at a byte that is not a continuation byte, and has at
most four bytes, all after the first continuation bytes. -/
theorem decodeRune_multi_bytes (s : GoString) (k : Nat) (hk : k < s.length)
    (h : k + 1 < (decodeRune s k).2) :
    (decodeRune s k).2 ≤ k + 4 ∧ ¬ isCont s[k] ∧
      ∀ i, k < i → i < (decodeRune s k).2 → ∃ b, s[i]? = some b ∧ isCont b := by
  rw [decodeRune_drop] at h ⊢
  have hd : s.drop k = s[k] :: s.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hg : ∀ i, k < i → s[i]? = (s.drop (k + 1))[i - (k + 1)]? := fun i hi => by
    rw [List.getElem?_drop]; congr 1; omega
  rw [hd] at h ⊢
  rcases decodeRune_shape s[k] (s.drop (k + 1)) with
    he | ⟨hs, ⟨b1, t', ht, h1, he⟩ | ⟨b1, b2, t', ht, h1, h2, he⟩ | ⟨b1, b2, b3, t', ht, h1, h2, h3, he⟩⟩
  · rw [he] at h; simp at h
  · rw [ht, he] at h ⊢
    refine ⟨by simp, hs, fun i hi hi' => ?_⟩
    simp only at hi'
    rw [hg i hi, ht]
    obtain rfl : i = k + 1 := by omega
    exact ⟨b1, by simp, h1⟩
  · rw [ht, he] at h ⊢
    refine ⟨by simp, hs, fun i hi hi' => ?_⟩
    simp only at hi'
    rw [hg i hi, ht]
    rcases (by omega : i = k + 1 ∨ i = k + 1 + 1) with rfl | rfl
    · exact ⟨b1, by simp, h1⟩
    · exact ⟨b2, by simp, h2⟩
  · rw [ht, he] at h ⊢
    refine ⟨by simp, hs, fun i hi hi' => ?_⟩
    simp only at hi'
    rw [hg i hi, ht]
    rcases (by omega : i = k + 1 ∨ i = k + 1 + 1 ∨ i = k + 1 + 2) with rfl | rfl | rfl
    · exact ⟨b1, by simp, h1⟩
    · exact ⟨b2, by simp, h2⟩
    · exact ⟨b3, by simp, h3⟩

/-- The UTF-8 encoding of a rune (or of U+FFFD, for an invalid one) has at most as many bytes as its
value needs, or three. -/
theorem runeString_length_le (r : w32) (n : Nat) (h1 : 1 ≤ n) (hr : r.toNat < 0x110000)
    (h2 : 0x80 ≤ r.toNat → 2 ≤ n) (h3 : 0x800 ≤ r.toNat → 3 ≤ n) (h4 : 0x10000 ≤ r.toNat → 4 ≤ n)
    (hv : ¬ r.toNat.isValidChar → 3 ≤ n) : (runeString (sint.Z r)).length ≤ n := by
  have hs : sint.Z r = (r.toNat : Int) := unicode.utf8.sint_of_toNat r (by omega)
  unfold runeString
  rw [List.length_map, String.length_utf8EncodeChar, hs]
  by_cases h : r.toNat.isValidChar
  · rw [ite_eq_left ⟨by omega, by simpa using h⟩, Int.toNat_natCast, Char.ofNat, dite_eq_left h]
    simp only [Char.utf8Size, UInt32.le_iff_toNat_le]
    change (if r.toNat ≤ 127 then 1 else if r.toNat ≤ 2047 then 2 else if r.toNat ≤ 65535 then 3
      else 4) ≤ n
    repeat' split
    all_goals omega
  · rw [ite_eq_right (by simp [h])]
    exact hv h

/-- A rune decoded from a string that is not U+FFFD is encoded in the bytes it was decoded from: its
encoding is no longer than what is left of the string. -/
theorem runeString_decode_le (s : GoString) (k : Nat) (hk : k < s.length)
    (h : (decodeRune s k).1 ≠ runeError) :
    k + (runeString (sint.Z (decodeRune s k).1)).length ≤ s.length := by
  rw [decodeRune_drop] at h ⊢
  have hd : s.drop k = s[k] :: s.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hlen : (s.drop (k + 1)).length = s.length - (k + 1) := List.length_drop
  rw [hd] at h ⊢
  simp only at h ⊢
  have hvalid : ∀ n : Nat, n < 0xd800 → n.isValidChar := fun n hn => Or.inl hn
  rcases decodeRune_shape s[k] (s.drop (k + 1)) with
    he | ⟨hs, ⟨b1, t', ht, h1, he⟩ | ⟨b1, b2, t', ht, h1, h2, he⟩ | ⟨b1, b2, b3, t', ht, h1, h2, h3, he⟩⟩
  · rw [he] at h ⊢
    by_cases h0 : s[k].toNat < 128
    · simp only [h0, ↓reduceIte] at h ⊢
      have hr := toNat_w32_of_w8 s[k]
      have := runeString_length_le (W32 (uint.Z s[k])) 1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun hn => absurd (hvalid _ (by omega)) hn)
      omega
    · simp [h0] at h
  · rw [ht] at hlen h ⊢
    rw [he] at h ⊢
    have hr : (rune2 s[k] b1).toNat = _ := val2 s[k] b1
    simp only [List.length_cons] at hlen
    have := runeString_length_le (rune2 s[k] b1) 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun hn => absurd (hvalid _ (by omega)) hn)
    simp only
    omega
  · rw [ht] at hlen h ⊢
    rw [he] at h ⊢
    have hr : (rune3 s[k] b1 b2).toNat = _ := val3 s[k] b1 b2
    simp only [List.length_cons] at hlen
    have := runeString_length_le (rune3 s[k] b1 b2) 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    simp only
    omega
  · rw [ht] at hlen h ⊢
    rw [he] at h ⊢
    have hr : (rune4 s[k] b1 b2 b3).toNat = _ := val4 s[k] b1 b2 b3
    simp only [List.length_cons] at hlen
    by_cases hb : (rune4 s[k] b1 b2 b3).toNat < 0x110000
    · have := runeString_length_le (rune4 s[k] b1 b2 b3) 4 (by omega) hb (by omega) (by omega)
        (by omega) (by omega)
      simp only
      omega
    · have hnv : ¬ (0 ≤ sint.Z (rune4 s[k] b1 b2 b3) ∧
          (sint.Z (rune4 s[k] b1 b2 b3)).toNat.isValidChar) := by
        rw [sint_of_toNat _ (by omega)]
        simp only [Int.toNat_natCast, Nat.isValidChar]
        omega
      simp only [runeString, List.length_map, String.length_utf8EncodeChar, hnv, ↓reduceIte]
      have : Char.utf8Size '\uFFFD' = 3 := by decide
      omega

/-- A decoding of one byte: the byte if it is ASCII, else `U+FFFD`. -/
theorem decodeRune_one (s : GoString) (k : Nat) (hk : k < s.length)
    (h : (decodeRune s k).2 = k + 1) :
    decodeRune s k = (if s[k].toNat < 128 then W32 (uint.Z s[k]) else runeError, k + 1) := by
  rw [decodeRune_drop] at h ⊢
  rw [List.drop_eq_getElem_cons hk] at h ⊢
  rcases decodeRune_shape s[k] (s.drop (k + 1)) with
    he | ⟨-, ⟨b1, t', ht, -, he⟩ | ⟨b1, b2, t', ht, -, -, he⟩ | ⟨b1, b2, b3, t', ht, -, -, -, he⟩⟩
  · rw [he]
  all_goals (rw [ht, he] at h; simp at h)

set_option maxRecDepth 100000 in
/-- A decoding of more than one byte depends only on its bytes. -/
theorem decodeRune_agree (t u : GoString) (h : 1 < (decodeRune t 0).2)
    (hu : ∀ i, i < (decodeRune t 0).2 → u[i]? = t[i]? ∧ i < u.length) :
    decodeRune u 0 = decodeRune t 0 := by
  match t with
  | [] =>
    have h0 : uint.Z ((List.drop 0 ([] : GoString)).getD 0 0) < 0x80 := by decide
    unfold decodeRune at h
    rw [ite_eq_left h0] at h
    exact absurd h (Nat.lt_irrefl 1)
  | b0 :: t =>
    rcases decodeRune_shape b0 t with
      he | ⟨-, ⟨b1, t', rfl, -, he⟩ | ⟨b1, b2, t', rfl, -, -, he⟩ | ⟨b1, b2, b3, t', rfl, -, -, -, he⟩⟩
    · rw [he] at h; simp at h
    · rw [he] at hu ⊢
      have h0 := hu 0 (by simp); have h1 := hu 1 (by simp)
      match u, h0, h1 with
      | c0 :: c1 :: u, h0, h1 =>
        obtain rfl : c0 = b0 := by simpa using h0
        obtain rfl : c1 = b1 := by simpa using h1
        exact he u
      | [_], _, h1 => simp at h1
      | [], h0, _ => simp at h0
    · rw [he] at hu ⊢
      have h0 := hu 0 (by simp); have h1 := hu 1 (by simp); have h2 := hu 2 (by simp)
      match u, h0, h1, h2 with
      | c0 :: c1 :: c2 :: u, h0, h1, h2 =>
        obtain rfl : c0 = b0 := by simpa using h0
        obtain rfl : c1 = b1 := by simpa using h1
        obtain rfl : c2 = b2 := by simpa using h2
        exact he u
      | [_, _], _, _, h2 => simp at h2
      | [_], _, h1, _ => simp at h1
      | [], h0, _, _ => simp at h0
    · rw [he] at hu ⊢
      have h0 := hu 0 (by simp); have h1 := hu 1 (by simp); have h2 := hu 2 (by simp)
      have h3 := hu 3 (by simp)
      match u, h0, h1, h2, h3 with
      | c0 :: c1 :: c2 :: c3 :: u, h0, h1, h2, h3 =>
        obtain rfl : c0 = b0 := by simpa using h0
        obtain rfl : c1 = b1 := by simpa using h1
        obtain rfl : c2 = b2 := by simpa using h2
        obtain rfl : c3 = b3 := by simpa using h3
        exact he u
      | [_, _, _], _, _, _, h3 => simp at h3
      | [_, _], _, _, h2, _ => simp at h2
      | [_], _, h1, _, _ => simp at h1
      | [], h0, _, _, _ => simp at h0

/-- A decoding that ends by byte `m` is the same in the first `m` bytes. -/
theorem decodeRune_take (s : GoString) (k m : Nat) (hk : k < m) (hm : m ≤ s.length)
    (h : (decodeRune s k).2 ≤ m) : decodeRune (s.take m) k = decodeRune s k := by
  have hkl : k < s.length := by omega
  have hkt : k < (s.take m).length := by rw [List.length_take]; omega
  have hs := decodeRune_snd s k hkl
  have ht := decodeRune_snd (s.take m) k hkt
  have hag : ∀ i, k + i < m → ((s.take m).drop k)[i]? = (s.drop k)[i]? := fun i hi => by
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_take, ite_eq_left hi]
  have e1 := decodeRune_drop s k
  have e2 := decodeRune_drop (s.take m) k
  have h1 : (decodeRune s k).2 = k + (decodeRune (s.drop k) 0).2 := by rw [e1]
  have h2 : (decodeRune (s.take m) k).2 = k + (decodeRune ((s.take m).drop k) 0).2 := by rw [e2]
  rw [List.length_take] at ht
  by_cases hL : 1 < (decodeRune (s.drop k) 0).2
  · rw [e1, e2, decodeRune_agree (s.drop k) ((s.take m).drop k) hL fun i hi =>
      ⟨hag i (by omega), by rw [List.length_drop, List.length_take]; omega⟩]
  · by_cases hL' : 1 < (decodeRune ((s.take m).drop k) 0).2
    · have := decodeRune_agree ((s.take m).drop k) (s.drop k) hL' fun i hi =>
        ⟨(hag i (by omega)).symm, by rw [List.length_drop]; omega⟩
      rw [this] at hL; exact absurd hL' hL
    · rw [decodeRune_one s k hkl (by omega), decodeRune_one (s.take m) k hkt (by omega)]
      simp only [List.getElem_take]

/-- **The runes up to a boundary.** If the decoding at byte `m` ends the string and no earlier one
runs past `m`, a range loop's last rune is the one at `m`, after those of `s.take m`. -/
theorem runes_last (s : GoString) (m : Nat) (hm : m < s.length) (hd : (decodeRune s m).2 = s.length)
    (H : ∀ k, k < m → (decodeRune s k).2 ≤ m) :
    runes s = runes (s.take m) ++ [(m, (decodeRune s m).1)] := by
  have hl : (s.take m).length = m := by rw [List.length_take]; omega
  suffices ∀ n k, m - k = n → k ≤ m → runesFrom s (s.length - k) k =
      runesFrom (s.take m) ((s.take m).length - k) k ++ [(m, (decodeRune s m).1)] by
    simpa [runes] using this m 0 rfl (Nat.zero_le _)
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k hn hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · have hs := decodeRune_snd s k (by omega)
      have hH := H k hk
      rw [runesFrom_cons s k (by omega), runesFrom_cons (s.take m) k (by omega),
        decodeRune_take s k m hk (by omega) hH, ih (m - (decodeRune s k).2) (by omega) _ rfl hH]
      rfl
    · rw [runesFrom_cons s k hm, runesFrom_end (s.take k) k (by omega), hd, Nat.sub_self]
      rfl

/-- `runes_last` at a byte that is not a continuation byte. -/
theorem runes_last_start (s : GoString) (m : Nat) (hm : m < s.length)
    (hd : (decodeRune s m).2 = s.length) (hs : ¬ isCont s[m]) :
    runes s = runes (s.take m) ++ [(m, (decodeRune s m).1)] := by
  refine runes_last s m hm hd fun k hk => ?_
  rcases Nat.lt_or_ge m (decodeRune s k).2 with h | h
  · obtain ⟨b, hb, hc⟩ := (decodeRune_multi_bytes s k (by omega) (by omega)).2.2 m hk h
    rw [List.getElem?_eq_getElem hm] at hb
    cases hb; exact absurd hc hs
  · exact h

/-- The last rune of a string ending in an ASCII byte is that byte. -/
theorem runes_concat_ascii (s : GoString) (b : w8) (hb : b.toNat < 128) :
    runes (s ++ [b]) = runes s ++ [(s.length, W32 (uint.Z b))] := by
  have hm : s.length < (s ++ [b]).length := by simp
  have hg : (s ++ [b])[s.length]'hm = b := by simp
  have hD : decodeRune (s ++ [b]) s.length = (W32 (uint.Z b), s.length + 1) :=
    go.decodeRune_ascii _ _ b (by simp) (by simp only [uint.Z]; omega)
  have := runes_last_start (s ++ [b]) s.length hm (by rw [hD]; simp)
    (by rw [hg]; unfold isCont; omega)
  rw [this, hD, List.take_left' rfl]

set_option maxRecDepth 100000 in
/-- The first rune of a string starting with an ASCII byte is that byte. -/
theorem runes_cons_ascii (b : w8) (s : GoString) (hb : b.toNat < 128) :
    runes (b :: s) = (0, W32 (uint.Z b)) :: (runes s).map fun e => (e.1 + 1, e.2) := by
  have hD : decodeRune (b :: s) 0 = (W32 (uint.Z b), 1) := unicode.utf8.decodeRune_ascii b s hb
  have hshift : ∀ k, decodeRune (b :: s) (k + 1) = ((decodeRune s k).1, (decodeRune s k).2 + 1) := by
    intro k
    rw [decodeRune_drop (b :: s), decodeRune_drop s k]
    simp only [List.drop_succ_cons]
    congr 1; omega
  have hF : ∀ fuel k, runesFrom (b :: s) fuel (k + 1) =
      (runesFrom s fuel k).map fun e => (e.1 + 1, e.2) := by
    intro fuel
    induction fuel with
    | zero => intro k; rfl
    | succ f ih =>
      intro k
      simp only [runesFrom, List.length_cons, Nat.add_lt_add_iff_right, hshift]
      split
      · rw [List.map_cons, ih]
      · rfl
  unfold runes
  rw [List.length_cons, runesFrom, ite_eq_left (by simp), hD]
  simp only
  rw [hF]

/-- If no decoding from one of the three bytes before a last byte that is not ASCII (one that is not
a continuation byte, with continuation bytes up to the last one) ends the string, the last rune is
the last byte, as `U+FFFD`. -/
theorem runes_last_err (s : GoString) (b : w8) (hl : s.length ≠ 0) (hb : s[s.length - 1]? = some b)
    (h128 : 128 ≤ b.toNat)
    (hno : ∀ k, k + 1 < s.length → s.length ≤ k + 4 → (∀ i, k < i → i + 1 < s.length →
        ∀ c, s[i]? = some c → isCont c) → (∀ c, s[k]? = some c → ¬ isCont c) →
        (decodeRune s k).2 ≠ s.length) :
    runes s = runes (s.take (s.length - 1)) ++ [(s.length - 1, runeError)] := by
  have hm : s.length - 1 < s.length := by omega
  have hg : s[s.length - 1] = b := by rw [List.getElem?_eq_getElem hm] at hb; exact Option.some.inj hb
  have hsn := decodeRune_snd s _ hm
  have hD := decodeRune_one s (s.length - 1) hm (by omega)
  rw [hg, ite_eq_right (by omega)] at hD
  have := runes_last s (s.length - 1) hm (by omega) fun k hk => by
    have hk' := decodeRune_snd s k (by omega)
    rcases Nat.lt_or_ge (s.length - 1) (decodeRune s k).2 with h | h
    · exfalso
      obtain ⟨h4, hs, hc⟩ := decodeRune_multi_bytes s k (by omega) (by omega)
      refine hno k (by omega) (by omega) (fun i hi hi' c hc' => ?_) (fun c hc' => ?_) (by omega)
      · obtain ⟨c', e, h⟩ := hc i hi (by omega)
        rw [hc'] at e; cases e; exact h
      · rw [List.getElem?_eq_getElem (by omega)] at hc'; cases hc'; exact hs
    · exact h
  rw [this, hD]

/-- **`DecodeLastRuneInString`'s backward scan** of a string whose last byte is not ASCII. It ends at
`m`, the last byte before the last one that is not a continuation byte, or, if the last four have
none, at the byte before them or at the start of the string: if the decoding at `m` ends the string
it is the last rune, else the last byte is, as `U+FFFD`. -/
theorem scan_last (s : GoString) (b : w8) (m : Nat) (hb : s[s.length - 1]? = some b)
    (h128 : 128 ≤ b.toNat)
    (hm : (m + 1 < s.length ∧ (∀ c, s[m]? = some c → ¬ isCont c) ∧
        ∀ i, m < i → i + 1 < s.length → ∀ c, s[i]? = some c → isCont c) ∨
      (∀ i, s.length ≤ i + 4 → i + 1 < s.length → ∀ c, s[i]? = some c → isCont c) ∧
        (m + 5 = s.length ∨ m = 0 ∧ s.length ≤ 4)) :
    ((decodeRune s m).2 = s.length → runes s = runes (s.take m) ++ [(m, (decodeRune s m).1)]) ∧
      ((decodeRune s m).2 ≠ s.length →
        runes s = runes (s.take (s.length - 1)) ++ [(s.length - 1, runeError)]) := by
  have hl : s.length ≠ 0 := fun h => by
    rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  rcases hm with ⟨hml, hst, hct⟩ | ⟨hct, hm⟩
  · have hg := List.getElem?_eq_getElem (show m < s.length by omega)
    refine ⟨fun h => runes_last_start s m (by omega) h (hst _ hg), fun h =>
      runes_last_err s b hl hb h128 fun k hk _ hkc hks => ?_⟩
    rcases Nat.lt_trichotomy k m with hkm | rfl | hkm
    · exact absurd (hkc m hkm hml _ hg) (hst _ hg)
    · exact h
    · have hgk := List.getElem?_eq_getElem (show k < s.length by omega)
      exact absurd (hct k hkm hk _ hgk) (hks _ hgk)
  · refine ⟨fun h => ?_, fun _ => runes_last_err s b hl hb h128 fun k hk hk4 _ hks => ?_⟩
    · by_cases h1 : m + 1 = s.length
      · exact runes_last s m (by omega) h fun k hk => by omega
      · have hd := decodeRune_multi_bytes s m (by omega) (by omega)
        rcases hm with hm | ⟨rfl, hm⟩
        · omega
        · exact absurd (hct 0 (by omega) (by omega) _
            (List.getElem?_eq_getElem (show 0 < s.length by omega))) hd.2.1
    · have hgk := List.getElem?_eq_getElem (show k < s.length by omega)
      exact absurd (hct k hk4 hk _ hgk) (hks _ hgk)

end go

end Perennial
