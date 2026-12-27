/-
`directIfaceN` (whether an interface stores a type's values in its data word) gives one answer at
every fuel at which it is defined; and kind 20 is an interface's.
-/
module

public import Perennial.Proof.reflect.Base

@[expose] public section

namespace Perennial

namespace reflect

theorem allTrue_mono {α : Type} (f g : α → Option Bool)
    (h : ∀ a b, f a = some b → g a = some b) :
    ∀ (l : List α) (b : Bool), allTrue (l.map f) = some b → allTrue (l.map g) = some b
  | [], b, hb => hb
  | a :: l, b, hb => by
    simp only [List.map_cons] at hb ⊢
    cases hf : f a with
    | none => rw [hf] at hb; simp [allTrue] at hb
    | some c =>
      rw [hf] at hb
      rw [h a c hf]
      cases c
      · exact hb
      · exact allTrue_mono f g h l b hb

section fuel
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

theorem zeroSizeN_succ (n : Nat) : ∀ (t : go.GoType) (b : Bool),
    zeroSizeN n t = some b → zeroSizeN (n + 1) t = some b := by
  induction n with
  | zero => intro t b h; cases h
  | succ n ih =>
    intro t b h
    have hm := notLayoutModelled_of_zeroSizeN h
    rw [zeroSizeN.eq_def] at h ⊢
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
    generalize _root_.Perennial.underlying t = u at *
    cases u <;> simp only at h ⊢ <;> try exact h
    · split at h
      · rename_i hl
        rw [ite_eq_left hl]
        split at h
        · rename_i h0; rw [ite_eq_left h0]; exact h
        · rename_i h0; rw [ite_eq_right h0]; exact ih _ _ h
      · cases h
    · split at h
      · rename_i hl
        rw [ite_eq_left hl]
        exact allTrue_mono _ _ (fun f c hc => ih _ _ hc) _ _ h
      · cases h

theorem directIfaceN_succ (n : Nat) : ∀ (t : go.GoType) (b : Bool),
    directIfaceN n t = some b → directIfaceN (n + 1) t = some b := by
  induction n with
  | zero => intro t b h; cases h
  | succ n ih =>
    intro t b h
    have hm := notLayoutModelled_of_directIfaceN h
    rw [directIfaceN.eq_def] at h ⊢
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
    generalize _root_.Perennial.underlying t = u at *
    cases u <;> simp only at h ⊢ <;> try exact h
    · split at h
      · rename_i hl
        rw [ite_eq_left hl]
        split at h
        · rename_i h0; rw [ite_eq_left h0]; exact ih _ _ h
        · rename_i h0; rw [ite_eq_right h0]; exact h
      · cases h
    · split at h
      · rename_i hl
        rw [ite_eq_left hl]
        split at h
        · exact h
        · rename_i f hf
          cases hd : directIfaceN n (go.fieldDeclType f) with
          | none => rw [hd] at h; cases h
          | some c =>
            rw [hd] at h
            rw [ih _ _ hd]
            cases c
            · exact h
            · exact allTrue_mono _ _ (fun f c hc => zeroSizeN_succ n _ _ hc) _ _ h
      · cases h

/-- `directIfaceN` gives one answer, whatever the fuel at which it is defined. -/
theorem directIfaceN_det {n m : Nat} {t : go.GoType} {b c : Bool} (h : directIfaceN n t = some b)
    (h' : directIfaceN m t = some c) : b = c := by
  have hle : ∀ (k n : Nat) (b : Bool), directIfaceN n t = some b →
      directIfaceN (n + k) t = some b := by
    intro k
    induction k with
    | zero => intro n b h; exact h
    | succ k ih => intro n b h; exact directIfaceN_succ _ _ _ (ih n b h)
  have h1 := hle m n b h
  have h2 := hle n m c h'
  rw [Nat.add_comm] at h2
  rw [h1] at h2
  exact Option.some.inj h2

/-- A type of kind `Interface` is an interface. -/
theorem isInterface_of_kind {u : go.GoType} (hk : go.kindOf u = some 20) :
    go.isInterfaceType u = true := by
  cases u <;> first | rfl | (simp [go.kindOf] at hk)

end fuel

end reflect

end Perennial
