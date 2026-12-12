/-
`unsafe.String` (`unsafe.Semantics.string_unfold`): over the byte points-to of its `n` bytes, it
returns the string of those bytes and leaves them read-only for good (a discarded fraction).
-/
module

public import Perennial.Golang.Theory.Unsafe
public import Perennial.Golang.Theory.String

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics] [go.StringSemantics]
variable {s : Stuckness} {E : CoPset}
open ProofMode
set_option linter.unusedSectionVars false

instance bytesPointsto_discard_persistent (l : Loc) (bs : List w8) :
    Persistent (bytesPointsto (GF := GF) l .discard bs) := by
  induction bs generalizing l <;> unfold bytesPointsto <;> infer_instance

theorem bytesPointsto_persist (l : Loc) (dq : DFrac) (bs : List w8) :
    bytesPointsto (GF := GF) l dq bs ⊢ |==> bytesPointsto l .discard bs := by
  induction bs generalizing l with
  | nil => unfold bytesPointsto; iintro _; imodintro; itrivial
  | cons b bs ih =>
    unfold bytesPointsto
    iintro ⟨Hb, Hbs⟩
    imod heapPointsto_persist l dq _ $$ Hb with Hb
    imod ih (l +ₗ 1) $$ Hbs with Hbs
    imodintro
    iframe

/-- The discarded bytes of a slice `slice.mk l n n` with `n` their number, as the slice. -/
theorem ownSlice_of_bytes_discard (l : Loc) (bs : List w8) (n : w64)
    (hn : sint.Z n = bs.length) (hne : bs ≠ []) :
    bytesPointsto (GF := GF) l .discard bs ⊢ (slice.mk l n n) ↦*{.discard} bs := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro Hb
  iright
  isplitl [Hb]
  · iapply (typedPointsto_byte_array l (sint.Z n) (array.mk (sint.Z n) bs) .discard hne).2
    iframe Hb
    ipureintro; exact hn.symm
  · ipureintro; exact Int.le_refl _

/-- A byte of a slice's typed points-to is its heap points-to. -/
theorem w8_typedPointsto_heap (l : Loc) (b : w8) (dq : DFrac) :
    typedPointsto (GF := GF) l b dq ⊢ heapPointsto l dq #b := by
  rw [typedPointsto_unseal_eq]
  change iprop(heapPointsto l dq #b ∗ ⌜l ≠ null⌝) ⊢ _
  iintro ⟨H, -⟩
  iexact H

/-- A byte points-to of at least one byte lies in `(0, maxAddr]`. -/
theorem bytesPointsto_addr_bounds (l : Loc) (dq : DFrac) (bs : List w8) (h : bs ≠ []) :
    bytesPointsto (GF := GF) l dq bs ⊢ ⌜0 < l.addr ∧ l.addr + bs.length ≤ maxAddr⌝ := by
  iintro Hb
  icases bytesPointsto_pos l dq bs h $$ Hb with %Hl
  icases (arrayElems_bytes l bs dq Hl).2 $$ Hb with Hb
  iapply arrayElems_bytes_bounds l bs dq h $$ Hb

/-- The rest of `unsafe.String` once its checks pass with the slice `b` of the bytes: a reader
is left on each byte, and the bytes are copied into the string. -/
theorem wp_unsafe_string_freeze (b : GoSlice) (bs : List w8) (Φ : val → IProp GF) :
    □ (b ↦*□ bs) -∗ Φ #(bs : GoString) -∗
    WP (let: "b" := #b in
         slice.forRange go.uint8 "b"
           (λ: "i" "_v", do: StartRead (IndexRef (go.SliceType go.uint8) ("b", "i"))) ;;
         Convert (go.SliceType go.uint8) go.string "b") @ s; E {{ Φ }} := by
  iintro #Hsl HΦ
  ihave %Hblen := ownSlice_len $$ Hsl
  wp_auto
  ihave IH : iprop(∃ (k : w64),
      "i" ∷ i_ptr ↦ k ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ (bs.length : Int)⌝) $$ [i]
  · iexists _
    iframe
    ipureintro
    exact ⟨by word, by word⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : (sint.Z k).toNat < bs.length := by word
    obtain ⟨x, Hx⟩ : ∃ x, bs[(sint.Z k).toNat]? = some x :=
      ⟨_, List.getElem?_eq_getElem Hlt⟩
    simp only [show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z b.len from ⟨Hk.1, Hif⟩, and_self,
      ↓reduceIte]
    wp_apply wp_load_slice_index b (sint.Z k) bs DFrac.discard x Hk.1 $$ [Hsl]
    · isplit
      · iexact Hsl
      · ipureintro; exact Hx
    iintro -
    wp_auto
    simp only [show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z b.len from ⟨Hk.1, Hif⟩, and_self,
      ↓reduceIte]
    icases ownSlice_elem_acc (sint.Z k) x b DFrac.discard bs Hk.1 Hx $$ Hsl with ⟨He, -⟩
    ihave He := w8_typedPointsto_heap _ _ _ $$ He
    wp_apply wp_start_read _ _ _ $$ He as -
    wp_for_post
    iframe
    iexists _
    iframe
    ipureintro
    exact ⟨by word, by word⟩
  · wp_apply wp_bytes_to_string b bs DFrac.discard $$ Hsl as -
    iexact HΦ

/-- `unsafe.String(l, n)` over the `n` bytes at `l`: their string, and the bytes left read-only
for good. For `n = 0` there are no bytes, and `l` is nil or an address in `(0, maxAddr]`. -/
theorem wp_unsafe_string {it : go.GoType} [go.IsInteger it]
    (l : Loc) (n : val) (bs : List w8) (dq : DFrac)
    (hn : n.isPanic = false)
    (hconv : ⟦Convert it go.int64, n⟧ ⤳[under] #(W64 bs.length))
    (haddr : bs = [] → l ≠ null → 0 < l.addr ∧ l.addr ≤ maxAddr) :
    {{ ▷ bytesPointsto (GF := GF) l dq bs }}
      (App (App (Val #(functions «unsafe».String [it])) (Val #l)) (Val n)) @ s; E
    {{ RET #(bs : GoString); bytesPointsto l .discard bs }} := by
  haveI := go.tagged_steps _ _ _ _ hconv
  wp_start as >Hbs
  wp_pures
  by_cases hnil : bs = []
  · subst hnil
    rw [show W64 (([] : List w8).length : Int) = W64 0 from rfl]
    ihave #Hdisc : bytesPointsto (GF := GF) l .discard [] $$ []
    · unfold bytesPointsto; itrivial
    by_cases hl : l = null
    · subst hl
      wp_apply_core wp_sliceOf_nil "unsafe.String" go.uint8 1
      ihave #Hsl := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
      iapply wp_unsafe_string_freeze slice.nil [] Φ $$ Hsl (HΦ $$ Hdisc)
    · have ⟨hl0, hlm⟩ := haddr rfl hl
      wp_apply_core wp_sliceOf "unsafe.String" go.uint8 1 l (W64 0) (by decide) hl0
        (by simp; omega) (by decide)
      ihave Harr := array_empty (V := w8) (GF := GF) l DFrac.discard hl
      ihave #Hsl := ownSlice_empty DFrac.discard (slice.mk l (W64 0) (W64 0)) rfl
        (show (0 : Int) ≤ sint.Z (W64 0) by decide) $$ Harr
      iapply wp_unsafe_string_freeze (slice.mk l (W64 0) (W64 0)) [] Φ $$ Hsl (HΦ $$ Hdisc)
  icases bytesPointsto_addr_bounds l dq bs hnil $$ Hbs with %Hbnd
  have hlen : sint.Z (W64 (bs.length : Int)) = bs.length := by simp [maxAddr] at Hbnd; word
  wp_apply_core wp_sliceOf "unsafe.String" go.uint8 1 l (W64 bs.length) (by omega) Hbnd.1
    (by rw [hlen]; push_cast; omega) (by decide)
  imod bytesPointsto_persist l dq bs $$ Hbs with #Hbs
  ihave #Hsl := ownSlice_of_bytes_discard l bs (W64 bs.length) hlen hnil $$ Hbs
  iapply wp_unsafe_string_freeze _ bs Φ $$ Hsl (HΦ $$ Hbs)

end proof

end Perennial
