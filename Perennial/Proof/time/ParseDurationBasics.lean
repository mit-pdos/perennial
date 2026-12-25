/-
The pure model of `ParseDuration` (`time/format.go`): `time.parseDuration s` is what it returns for
the text `s`.

A text is an optional sign and then components, each a decimal number with an optional fraction and
a unit (`time.unitNanos`: `ns`, `us`, `µs`, `μs`, `ms`, `s`, `m`, `h`); or a sign and `0`.
`time.parseComp` reads one component, `time.durLoop` adds them up, and laws read back a text written
as components (`time.parseComp_text`, `time.durLoop_cons`).

The one thing the model does not say is the value of a fraction that is not computed exactly: Go
computes a fraction `f / 10 ^ k` of a unit of `n` nanoseconds as `uint64(float64(f) * (float64(n) /
10 ^ k))`, which is `f * n / 10 ^ k` when `10 ^ k` divides `n` (or `f = 0`); for other fractions
(more digits than the unit has: `0.0001us`, `1.0000005ms`) the model's answer is `inexact`.
-/
module

public import Perennial.Golang.Theory.FloatRound

@[expose] public section

namespace Perennial

namespace time

/-- `c` is a decimal digit. -/
def isDecDigit (c : w8) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

/-- The number whose decimal digits are `ds`, most significant first. -/
def digitsNat (ds : GoString) : Nat := ds.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

/-- The units of `ParseDuration`, in nanoseconds. -/
def unitNanos (u : GoString) : Option Nat :=
  if u = go!"h" then some 3600000000000
  else if u = go!"m" then some 60000000000
  else if u = go!"s" then some 1000000000
  else if u = go!"ms" then some 1000000
  else if u = go!"μs" then some 1000
  else if u = go!"µs" then some 1000
  else if u = go!"us" then some 1000
  else if u = go!"ns" then some 1
  else none

/-- `c` may be in a unit: neither `.` nor a digit. -/
def isUnitByte (c : w8) : Bool := !(decide (c = W8 46) || isDecDigit c)

/-- What reading one component of a duration's text gives: `v` nanoseconds and the rest of the
text, an error, or a number of nanoseconds this model does not determine. -/
inductive CompRes where
  | ok (v : Nat) (rest : GoString)
  | err
  | inexact
deriving DecidableEq

/-- What a duration's text gives: `n` nanoseconds, an error, or some result that this model does not
determine (a fraction finer than its unit's nanoseconds). -/
inductive DurRes where
  | ok (n : Int)
  | err
  | inexact
deriving DecidableEq

/-- The optional fraction at the start of `s`: its digits, and what follows. -/
def splitFrac : GoString → GoString × GoString
  | [] => ([], [])
  | c :: s => if c = W8 46 then (s.takeWhile isDecDigit, s.dropWhile isDecDigit) else ([], c :: s)

/-- The component `ds.fs` of a unit of `n` nanoseconds, with the rest of the text after it. An
error if it exceeds `2 ^ 63` nanoseconds. -/
def compValue (ds fs : GoString) (n : Nat) (rest : GoString) : CompRes :=
  if 2 ^ 63 < digitsNat ds * n then .err
  else if digitsNat fs ≠ 0 ∧ ¬ 10 ^ fs.length ∣ n then .inexact
  else if 2 ^ 63 < digitsNat ds * n + digitsNat fs * (n / 10 ^ fs.length) then .err
  else .ok (digitsNat ds * n + digitsNat fs * (n / 10 ^ fs.length)) rest

/-- `ParseDuration`'s loop body: the first component of `s`. -/
def parseComp (s : GoString) : CompRes :=
  let ds := s.takeWhile isDecDigit
  let (fs, s') := splitFrac (s.dropWhile isDecDigit)
  if ds = [] ∧ fs = [] then .err
  else
    match unitNanos (s'.takeWhile isUnitByte) with
    | none => .err
    | some n => compValue ds fs n (s'.dropWhile isUnitByte)

/-- `ParseDuration`'s loop over the components of `s` (at most `fuel` of them), `d` nanoseconds read
so far. Go adds the components in `uint64` and refuses a sum above `2 ^ 63`, but each component may be
`2 ^ 63` itself, so that a sum of `2 ^ 64` wraps to zero unnoticed
(`ParseDuration("9223372036854775808ns9223372036854775808ns")` is `0, nil`): hence the `%`. -/
def durLoop : Nat → Nat → GoString → DurRes
  | _, d, [] => .ok d
  | 0, _, _ :: _ => .err
  | fuel + 1, d, c :: s =>
    match parseComp (c :: s) with
    | .err => .err
    | .inexact => .inexact
    | .ok v rest =>
      if 2 ^ 63 < (d + v) % 2 ^ 64 then .err else durLoop fuel ((d + v) % 2 ^ 64) rest

/-- The sign of a duration's text (whether it is `-`), and what follows. -/
def splitSign : GoString → Bool × GoString
  | [] => (false, [])
  | c :: s => if c = W8 45 then (true, s) else if c = W8 43 then (false, s) else (false, c :: s)

/-- `ParseDuration`'s end, the components' sum in: the sign, and an error if the duration is `2 ^ 63`
(which is one only negated). -/
def finishDur (neg : Bool) : DurRes → DurRes
  | .ok d => if neg then .ok (-d) else if 2 ^ 63 - 1 < d then .err else .ok d
  | r => r

/-- The duration of the text `t` after its sign. -/
def parseUnsigned (neg : Bool) (t : GoString) : DurRes :=
  if t = go!"0" then .ok 0 else if t = [] then .err else finishDur neg (durLoop t.length 0 t)

/-- **What `ParseDuration(s)` returns**: the duration `s` denotes in nanoseconds, or an error (or
`inexact`: no claim). -/
def parseDuration (s : GoString) : DurRes := parseUnsigned (splitSign s).1 (splitSign s).2

theorem splitSign_length_le (s : GoString) : (splitSign s).2.length ≤ s.length := by
  cases s with
  | nil => simp [splitSign]
  | cons c t =>
    simp only [splitSign]
    repeat' split
    all_goals simp

/-! ## Digits -/

theorem isDecDigit_iff (c : w8) : isDecDigit c = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp [isDecDigit]

@[simp] theorem digitsNat_nil : digitsNat [] = 0 := rfl

theorem digitsNat_snoc (ds : GoString) (c : w8) :
    digitsNat (ds ++ [c]) = digitsNat ds * 10 + (c.toNat - 48) := by
  simp [digitsNat]

private theorem foldl_digits_le (ds : GoString) :
    ∀ a : Nat, a ≤ ds.foldl (fun a c => a * 10 + (c.toNat - 48)) a := by
  induction ds with
  | nil => simp
  | cons c t ih =>
    intro a
    have := ih (a * 10 + (c.toNat - 48))
    simp only [List.foldl_cons]
    omega

theorem digitsNat_le_append (p q : GoString) : digitsNat p ≤ digitsNat (p ++ q) := by
  unfold digitsNat
  rw [List.foldl_append]
  exact foldl_digits_le q _

private theorem foldl_digits_lt (ds : GoString) (h : ∀ c ∈ ds, isDecDigit c = true) :
    ∀ a : Nat, ds.foldl (fun a c => a * 10 + (c.toNat - 48)) a < (a + 1) * 10 ^ ds.length := by
  induction ds with
  | nil => simp
  | cons c t ih =>
    intro a
    have h1 := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (a * 10 + (c.toNat - 48))
    have h2 := (isDecDigit_iff c).1 (h c List.mem_cons_self)
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    refine Nat.lt_of_lt_of_le h1 ?_
    rw [Nat.mul_comm (10 ^ t.length) 10, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

theorem digitsNat_lt (ds : GoString) (h : ∀ c ∈ ds, isDecDigit c = true) :
    digitsNat ds < 10 ^ ds.length := by
  have := foldl_digits_lt ds h 0
  rwa [Nat.zero_add, Nat.one_mul] at this

/-- A prefix of `s` whose bytes satisfy `p`, up to the end of `s` or a byte that does not, is
`s.takeWhile p`. -/
theorem takeWhile_eq_take {p : w8 → Bool} (s : GoString) (j : Nat)
    (h : ∀ c ∈ s.take j, p c = true) (hend : ∀ c, s[j]? = some c → p c = false) :
    s.takeWhile p = s.take j ∧ s.dropWhile p = s.drop j := by
  have hs : s = s.take j ++ s.drop j := (List.take_append_drop j s).symm
  have hd : (s.drop j).takeWhile p = [] ∧ (s.drop j).dropWhile p = s.drop j := by
    cases hc : s.drop j with
    | nil => simp
    | cons c t =>
      have : s[j]? = some c := by
        have := congrArg (·[0]?) hc
        simpa using this
      simp [hend c this]
  constructor
  · conv => lhs; rw [hs]
    rw [List.takeWhile_append_of_pos h, hd.1, List.append_nil]
  · conv => lhs; rw [hs]
    rw [List.dropWhile_append_of_pos h, hd.2]

/-- Such a prefix, one byte longer. -/
theorem take_succ_all {p : w8 → Bool} (s : GoString) (j : Nat) (c : w8) (hc : s[j]? = some c)
    (h : ∀ c ∈ s.take j, p c = true) (hp : p c = true) :
    s.take (j + 1) = s.take j ++ [c] ∧ ∀ c ∈ s.take (j + 1), p c = true := by
  have e : s.take (j + 1) = s.take j ++ [c] := by rw [List.take_add_one, hc]; rfl
  refine ⟨e, fun x hx => ?_⟩
  rw [e, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx
  · exact hp

/-- `s[j:len(s)]`. -/
theorem slice_to_end (s : GoString) (j : Nat) (hj : j ≤ s.length) (hl : s.length < 2 ^ 63) :
    (s.drop (sint.nat (W64 (j : Int)))).take
      (sint.nat (W64 (s.length : Int)) - sint.nat (W64 (j : Int))) = s.drop j := by
  rw [show sint.nat (W64 (j : Int)) = j by word, show sint.nat (W64 (s.length : Int)) = s.length by word]
  exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)

/-- `s[1:len(s)]`. -/
theorem slice_tail (c : w8) (t : GoString) (hl : t.length + 1 < 2 ^ 63) :
    ((c :: t).drop 1).take (sint.nat (W64 ((c :: t).length : Int)) - 1) = t := by
  rw [show sint.nat (W64 ((c :: t).length : Int)) = t.length + 1 by simp only [List.length_cons]; word]
  simp

theorem take_prefix_takeWhile {p : w8 → Bool} (s : GoString) (j : Nat)
    (h : ∀ c ∈ s.take j, p c = true) : ∃ q, s.takeWhile p = s.take j ++ q := by
  refine ⟨(s.drop j).takeWhile p, ?_⟩
  conv => lhs; rw [← List.take_append_drop j s]
  exact List.takeWhile_append_of_pos h

theorem takeWhile_all {p : w8 → Bool} (s : GoString) : ∀ c ∈ s.takeWhile p, p c = true := by
  intro c hc
  have := List.all_takeWhile (p := p) (l := s)
  rw [List.all_eq_true] at this
  exact this c hc

/-! ## Reading back a text written as components -/

/-- A unit's bytes are unit bytes. -/
theorem unitNanos_bytes {u : GoString} {n : Nat} (h : unitNanos u = some n) :
    (∀ c ∈ u, isUnitByte c = true) ∧ u ≠ [] ∧ 1 ≤ n ∧ n ≤ 3600000000000 := by
  unfold unitNanos at h
  repeat' split at h
  all_goals first
    | (subst_vars; cases h; refine ⟨by decide, by decide, by decide, by decide⟩)
    | cases h

/-- `rest` is empty or starts with a component (`.` or a digit). -/
def compStart (rest : GoString) : Prop := ∀ c, rest.head? = some c → isUnitByte c = false

theorem takeWhile_append_stop {p : w8 → Bool} (a b : GoString) (ha : ∀ c ∈ a, p c = true)
    (hb : ∀ c, b.head? = some c → p c = false) :
    (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b := by
  rw [List.takeWhile_append_of_pos ha, List.dropWhile_append_of_pos ha]
  cases b with
  | nil => simp
  | cons c t => simp [hb c rfl]

/-- The text of a fraction with the digits `fs`: nothing, or `.` and the digits. -/
def fracPart (fs : GoString) : GoString := if fs = [] then [] else W8 46 :: fs

/-- **A component written as digits, an optional fraction and a unit** (then the end of the text or
another component) is read back: `ds.fs` units. -/
theorem parseComp_text {ds fs u rest : GoString} {n : Nat} (hds : ∀ c ∈ ds, isDecDigit c = true)
    (hfs : ∀ c ∈ fs, isDecDigit c = true) (hne : ds ≠ [] ∨ fs ≠ []) (hu : unitNanos u = some n)
    (hr : compStart rest) :
    parseComp (ds ++ (fracPart fs ++ (u ++ rest))) = compValue ds fs n rest := by
  obtain ⟨hub, hune, -, -⟩ := unitNanos_bytes hu
  have hnd : ∀ c, isUnitByte c = true → isDecDigit c = false ∧ c ≠ W8 46 := by
    intro c hc
    simp only [isUnitByte, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
    exact ⟨hc.2, hc.1⟩
  have huh : ∀ c, (u ++ rest).head? = some c → isDecDigit c = false ∧ c ≠ W8 46 := by
    intro c hc
    cases u with
    | nil => exact absurd rfl hune
    | cons x t =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      exact hnd x (hub x List.mem_cons_self)
  have h1 := takeWhile_append_stop (p := isDecDigit) ds (fracPart fs ++ (u ++ rest)) hds (by
    intro c hc
    unfold fracPart at hc
    split at hc
    · exact (huh c hc).1
    · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc; decide)
  have h2 : splitFrac (fracPart fs ++ (u ++ rest)) = (fs, u ++ rest) := by
    unfold fracPart
    split
    · rename_i h
      subst h
      rw [List.nil_append]
      cases hx : u ++ rest with
      | nil => rfl
      | cons c t => simp only [splitFrac, (huh c (by rw [hx]; rfl)).2, ↓reduceIte]
    · have h3 := takeWhile_append_stop (p := isDecDigit) fs (u ++ rest) hfs (fun c hc => (huh c hc).1)
      simp only [List.cons_append, splitFrac, ↓reduceIte, h3]
  have h4 := takeWhile_append_stop (p := isUnitByte) u rest hub hr
  unfold parseComp
  simp only [h1, h2, h4, hu]
  rw [ite_eq_right (by rintro ⟨a, b⟩; rcases hne with h | h <;> contradiction)]

/-- `compValue` of a component that fits, whose fraction is of whole nanoseconds. -/
theorem compValue_ok {ds fs rest : GoString} {n : Nat}
    (hd : digitsNat fs = 0 ∨ 10 ^ fs.length ∣ n)
    (hle : digitsNat ds * n + digitsNat fs * (n / 10 ^ fs.length) ≤ 2 ^ 63) :
    compValue ds fs n rest = .ok (digitsNat ds * n + digitsNat fs * (n / 10 ^ fs.length)) rest := by
  unfold compValue
  rw [ite_eq_right (by omega), ite_eq_right (by rintro ⟨h1, h2⟩; rcases hd with h | h <;> contradiction),
    ite_eq_right (by omega)]

/-- The loop over a first component of `v` nanoseconds that still fits. -/
theorem durLoop_cons {fuel d v : Nat} {s rest : GoString} (hs : s ≠ [])
    (hc : parseComp s = .ok v rest) (hle : d + v ≤ 2 ^ 63) :
    durLoop (fuel + 1) d s = durLoop fuel (d + v) rest := by
  cases s with
  | nil => exact absurd rfl hs
  | cons c t =>
    rw [durLoop, hc]
    simp only
    rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]

@[simp] theorem durLoop_nil (fuel d : Nat) : durLoop fuel d [] = .ok d := by
  cases fuel <;> rfl

theorem splitFrac_length_le (t : GoString) : (splitFrac t).2.length ≤ t.length := by
  cases t with
  | nil => simp [splitFrac]
  | cons c t =>
    by_cases hc : c = W8 46
    · have := (List.dropWhile_sublist (l := t) isDecDigit).length_le
      simp only [splitFrac, hc, ↓reduceIte, List.length_cons]; omega
    · simp only [splitFrac, hc, ↓reduceIte]; exact Nat.le_refl _

theorem splitFrac_digits (t : GoString) : ∀ c ∈ (splitFrac t).1, isDecDigit c = true := by
  cases t with
  | nil => simp [splitFrac]
  | cons c t =>
    by_cases hc : c = W8 46
    · simp only [splitFrac, hc, ↓reduceIte]; exact takeWhile_all t
    · simp only [splitFrac, hc, ↓reduceIte, List.not_mem_nil, false_implies, implies_true]

/-- A component is not empty: what follows it is shorter. -/
theorem parseComp_rest_lt {s rest : GoString} {v : Nat} (h : parseComp s = .ok v rest) :
    rest.length < s.length := by
  unfold parseComp at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i n hn
  obtain ⟨-, hne, -⟩ := unitNanos_bytes hn
  have hrest : rest = (splitFrac (s.dropWhile isDecDigit)).2.dropWhile isUnitByte := by
    unfold compValue at h
    repeat' split at h
    all_goals cases h
    rfl
  have h1 : (s.dropWhile isDecDigit).length ≤ s.length := (List.dropWhile_sublist _).length_le
  have h3 := splitFrac_length_le (s.dropWhile isDecDigit)
  have h4 := congrArg List.length
    (List.takeWhile_append_dropWhile (p := isUnitByte) (l := (splitFrac (s.dropWhile isDecDigit)).2))
  rw [List.length_append] at h4
  have h5 := List.length_pos_iff.2 hne
  rw [hrest]
  omega

/-! ## The fraction, computed in `float64` -/

/-- `leadingFraction`'s number `f` and scale (a `float64`) for the digits `fs`. -/
def fracOf (fs : GoString) (f scale : w64) : Prop :=
  (fs.length ≤ 15 ∨ digitsNat fs = 0 → f = W64 (digitsNat fs : Int)) ∧
    (fs.length ≤ 15 → ieee754.binary64.decode scale = .finite false ((10 ^ fs.length : Nat) : Rat))

open ieee754 in
/-- **A fraction of whole nanoseconds is computed exactly**: `uint64(float64(f) * (float64(n) /
scale))` is `f * (n / 10 ^ k)`, for `f < 10 ^ k`, `10 ^ k` dividing a unit `n`, and `scale` the
`float64` `10 ^ k`. -/
theorem float_frac {f n k : Nat} {fv nv scale q p : w64} (hf : f < 10 ^ k) (hd : 10 ^ k ∣ n)
    (hn1 : 1 ≤ n) (hn : n ≤ 3600000000000) (hfv : fv.toNat = f) (hnv : nv.toNat = n)
    (hs : binary64.decode scale = .finite false ((10 ^ k : Nat) : Rat))
    (hq : float64Encodes (float64Div (uint64ToFloat64 nv) scale) q)
    (hp : float64Encodes (float64Mul (uint64ToFloat64 fv) q) p) :
    float64Trunc p = some ((f * (n / 10 ^ k) : Nat) : Int) ∧ f * (n / 10 ^ k) < n := by
  obtain ⟨m, rfl⟩ := hd
  have h10 : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hm : 10 ^ k * m / 10 ^ k = m := Nat.mul_div_cancel_left m h10
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hn1
    · exact h
  have hk : 10 ^ k ≤ 10 ^ k * m := Nat.le_mul_of_pos_right _ hm1
  have hmle : m ≤ 10 ^ k * m := Nat.le_mul_of_pos_left _ h10
  have hfm : f * m < 10 ^ k * m := Nat.mul_lt_mul_of_pos_right hf hm1
  have e1 := decode_uint64ToFloat64 (v := nv) (by omega)
  rw [hnv, Nat.mul_comm] at e1
  have e2 := decode_uint64ToFloat64 (v := fv) (by omega)
  rw [hfv] at e2
  have e3 := float64Div_natCast (by omega) e1 hs hq (by omega)
  have e4 := float64Mul_natCast e2 e3 hp (by omega)
  rw [hm]
  refine ⟨?_, hfm⟩
  rw [float64Trunc_of_decode e4]
  simp only [Bool.false_eq_true, ↓reduceIte, floor_natCast']

end time

end Perennial
