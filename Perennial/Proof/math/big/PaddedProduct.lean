/-
Recursive division clears an oversized scratch slice for the trial product.
The normalized result may later be resliced to include the zero padding.
-/
module

public import Perennial.Proof.math.big.FixedProduct
public import Perennial.Proof.math.big.BitUpdate
public import Perennial.Proof.math.big.Quotient

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A capped scratch slice and a separately owned capped input cannot
share the last address checked by alias, even when the input is shortened. -/
theorem apart_prefix (z x : GoSlice) (zs xs : List w64) (dq : DFrac) (k : w64)
    (hz : z.cap = z.len) (hx : x.cap = x.len) :
    (z ↦* zs ∗ x ↦*{dq} xs : IProp GF) ⊢
      ⌜apart (GF := GF) (hG := hG) z (slice.slice x w64 (W64 0) k)⌝ := by
  iintro ⟨Hz, Hx⟩
  ihave %lz := ownSlice_len $$ Hz
  ihave %lx := ownSlice_len $$ Hx
  by_cases h : apart (GF := GF) (hG := hG) z (slice.slice x w64 (W64 0) k)
  · ipureintro; exact h
  unfold apart at h
  obtain ⟨zp, xp, he⟩ := Classical.byContradiction (fun h' => h h')
  rw [(slice_prefix_len _ _).2] at xp he
  simp only [sliceIndexRef, slice.slice, show sint.Z (W64 0) = 0 from rfl,
    go.arrayIndexRef_0] at he
  have iz : (sint.Z z.cap - 1).toNat < zs.length := by word
  have ix : (sint.Z x.cap - 1).toNat < xs.length := by word
  icases ownSlice_elem_acc (sint.Z z.cap - 1) _ z _ zs (by omega)
    (List.getElem?_eq_getElem iz) $$ Hz with ⟨Hz, -⟩
  icases ownSlice_elem_acc (sint.Z x.cap - 1) _ x _ xs (by omega)
    (List.getElem?_eq_getElem ix) $$ Hx with ⟨Hx, -⟩
  unfold sliceIndexRef
  rw [he]
  icases typedPointsto_own_false (V := w64) (by decide) $$ [$Hz $Hx] with %hfalse
  contradiction


/-- The trial product occupies a normalized prefix, and reading the
entire buffer gives the same value. -/
structure PaddedProduct (z r : GoSlice) (rs : List w64) (value : Int) : Prop where
  prefix_eq : r = slice.slice z w64 (W64 0) r.len
  bounds : 0 ≤ sint.Z r.len ∧ sint.Z r.len ≤ sint.Z z.len
  normal : natNormalized (rs.take (sint.nat r.len))
  result : natValue (rs.take (sint.nat r.len)) = value
  full : natValue rs = value

omit [GooseSemantics] in
/-- The correction loop may extend the product to s words before subtracting
the low divisor. This also holds if the original product was empty. -/
theorem PaddedProduct.extend {z r : GoSlice} {rs : List w64} {v : Int}
    (h : PaddedProduct (GF := GF) (hG := hG) z r rs v) (n : Nat) (hn : sint.nat r.len ≤ n) :
    natValue (rs.take n) = v := by
  have hmono : ∀ (xs : List w64) (k : Nat), natValue (xs.take k) ≤ natValue xs := by
    intro xs k
    have he := natValue_append (xs.take k) (xs.drop k)
    rw [List.take_append_drop] at he
    have := Int.mul_nonneg (Int.le_of_lt (radix_pos (xs.take k).length)) (natValue_nonneg (xs.drop k))
    omega
  have ht := hmono (rs.take n) (sint.nat r.len)
  rw [List.take_take, Nat.min_eq_left hn, h.result] at ht
  have := hmono rs n
  rw [h.full] at this
  omega

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 1200000 in
theorem wp_padded_product_small
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (p : Loc) (z x y : GoSlice) (n : Nat) (xs ys : List w64) (dx dy : DFrac) (a b : w64)
    (hz : z.cap = z.len) (hx : x.cap = x.len) (hy : y.cap = y.len)
    (ha : 0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z x.len)
    (hb : 0 ≤ sint.Z b ∧ sint.Z b ≤ sint.Z y.len)
    (hw : sint.nat a + sint.nat b ≤ n) (hn : Min.min (sint.nat a) (sint.nat b) < 40) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        z ↦* List.replicate n (W64 0) ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (z @!! nat.ty @!! go!"mul")) (Val #p))
        (Val #(slice.slice x w64 (W64 0) a))) (Val #(slice.slice y w64 (W64 0) b)))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜PaddedProduct (GF := GF) (hG := hG) z r rs
          (natValue (xs.take (sint.nat a)) * natValue (ys.take (sint.nat b)))⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hx, Hy⟩ HΦ
  ihave %ax := apart_prefix z x _ _ dx a hz hx $$ [$Hz $Hx]
  ihave %ay := apart_prefix z y _ _ dy b hz hy $$ [$Hz $Hy]
  ihave %lz := ownSlice_len $$ Hz
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  rw [List.length_replicate] at lz
  let m := a+b
  have hm : 0 ≤ sint.Z m ∧ sint.Z m ≤ sint.Z z.len := by unfold m; word
  have l : sint.nat m = sint.nat a + sint.nat b := by unfold m; word
  have la : (xs.take (sint.nat a)).length = sint.nat a := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  have lb : (ys.take (sint.nat b)).length = sint.nat b := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  icases (ownSlice_split_all m z _ _ hm).1 $$ Hz with ⟨Hz, Htail⟩
  have sx := ownSlice_split_all (GF := GF) a x dx xs ha
  have sy := ownSlice_split_all (GF := GF) b y dy ys hb
  icases sx.1 $$ Hx with ⟨Hx, Hxt⟩
  icases sy.1 $$ Hy with ⟨Hy, Hyt⟩
  rw [List.take_replicate, Nat.min_eq_left (by omega), List.drop_replicate]
  wp_apply wp_mul_fixed_small wp_alias wp_make wp_mulAddVWW wp_norm wp_basicMul
    p z (slice.slice z w64 (W64 0) m) _ _ (List.replicate (sint.nat m) (W64 0)) _ _ dx dy
    (by rw [(slice_prefix_len _ _).1]) ax ay (by rw [List.length_replicate, la, lb, l])
    (by rw [la, lb]; exact hn) $$ [$Hz $Hx $Hy] as %r ⟨%rs, Hz, Hx, Hy, %hr⟩
  ihave Hx := sx.2 $$ [$Hx $Hxt]
  ihave Hy := sy.2 $$ [$Hy $Hyt]
  ihave %lr := ownSlice_len $$ Hz
  have ll : rs.length = sint.nat m := by rw [lr.1, (slice_prefix_len _ _).1]
  ihave Hz := combine_words z m rs _ ll hm $$ [$Hz $Htail]
  iapply HΦ
  iexists _
  iframe
  ipureintro
  obtain ⟨he, hrr, hnorm, hval, hclear⟩ := hr
  rw [(slice_prefix_len _ _).1] at hrr
  rw [slice_slice_zero _ _ _ _ (by decide)] at he
  constructor
  · exact he
  · omega
  · rw [List.take_append_of_le_length (by word)]; exact hnorm
  · rw [List.take_append_of_le_length (by word)]; exact hval
  rw [natValue_pad]
  exact hclear (natValue_pad [] _)

end Perennial.math.big
