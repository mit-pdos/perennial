/- Connect general multiplication into reusable storage to recursive division. -/
module

public import Perennial.Proof.math.big.LargeProduct
public import Perennial.Proof.math.big.DivisionStep

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem paddedMul_of_fixed (mul : ∀ N, fixedMul (GF := GF) (hG := hG) N) (M : Nat) :
    paddedMul (GF := GF) (hG := hG) M :=
    fun p s F z x y n xs ys dx dy a b hz hx hy ha hb hw _ cov => by
  iintro %Φ ⟨#Hpkg, Hp, HF, Hz, Hx, Hy⟩ HΦ
  ihave %ax := apart_prefix z x _ _ dx a hz hx $$ [$Hz $Hx]
  ihave %ay := apart_prefix z y _ _ dy b hz hy $$ [$Hz $Hy]
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  have la : (xs.take (sint.nat a)).length = sint.nat a := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  have lb : (ys.take (sint.nat b)).length = sint.nat b := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  have sx := ownSlice_split_all (GF := GF) a x dx xs ha
  have sy := ownSlice_split_all (GF := GF) b y dy ys hb
  let G := iprop(F ∗ slice.slice x w64 a x.len ↦*{dx} xs.drop (sint.nat a) ∗
    slice.slice y w64 b y.len ↦*{dy} ys.drop (sint.nat b))
  have frame : ProductFrame s G z (slice.slice x w64 (W64 0) a) (slice.slice y w64 (W64 0) b)
      (xs.take (sint.nat a)) (ys.take (sint.nat b)) dx dy := by
    constructor
    · intro zs
      have h := cov zs
      unfold covers G
      unfold covers at h
      iintro ⟨⟨HF, Hxt, Hyt⟩, Hz, Hx, Hy⟩
      ihave Hx := sx.2 $$ [$Hx $Hxt]
      ihave Hy := sy.2 $$ [$Hy $Hyt]
      icases h $$ [$HF $Hz $Hx $Hy] with ⟨%ws, Hs, Hclose⟩
      iexists ws; iframe Hs
      iintro Hs
      icases Hclose $$ Hs with ⟨HF, Hz, Hx, Hy⟩
      icases sx.1 $$ Hx with ⟨Hx, Hxt⟩
      icases sy.1 $$ Hy with ⟨Hy, Hyt⟩
      iframe
    intro t ts zs ht
    unfold G
    iintro ⟨Ht, ⟨-, Hxt, Hyt⟩, Hz, Hx, Hy⟩
    ihave Hx := sx.2 $$ [$Hx $Hxt]
    ihave Hy := sy.2 $$ [$Hy $Hyt]
    ihave %tx := apart_prefix t x _ _ dx a ht hx $$ [$Ht $Hx]
    ihave %ty := apart_prefix t y _ _ dy b ht hy $$ [$Ht $Hy]
    ihave %tz := apart_prefix t z ts zs _ z.len ht hz $$ [$Ht $Hz]
    rw [← slice_slice_trivial (V := w64)] at tz
    ipureintro; exact ⟨tx, ty, tz⟩
  icases sx.1 $$ Hx with ⟨Hx, Hxt⟩
  icases sy.1 $$ Hy with ⟨Hy, Hyt⟩
  ihave HG : G $$ [HF Hxt Hyt]
  · unfold G; iframe
  ihave Hp : (stackAfter p s : IProp GF) $$ [Hp]
  · unfold stackAfter; ileft; iframe
  wp_apply wp_mul_scratch (mul n) p s G z z _ _ (List.replicate n (W64 0)) _ _ dx dy
    (slice_slice_trivial _) ax ay (by rw [List.length_replicate, la, lb]; exact hw)
    (by rw [la, lb]; exact hw) frame $$ [$Hp $HG $Hz $Hx $Hy]
    as %r ⟨%rs, Hp, ⟨HF, Hxt, Hyt⟩, Hz, Hx, Hy, %hr⟩
  ihave Hx := sx.2 $$ [$Hx $Hxt]
  ihave Hy := sy.2 $$ [$Hy $Hyt]
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  exact ⟨hr.prefix_eq, hr.bounds, hr.normal, hr.result, hr.cleared (natValue_pad [] _)⟩

variable [package_sem : math.big.Assumptions]

/-- Mutual induction with Karatsuba. Its three subproducts have smaller
total width, including when the two halves differ by one word. -/
theorem fixedMul_all
    (kar : ∀ N, fixedMul (GF := GF) (hG := hG) N →
      equalProduct (GF := GF) (hG := hG) (N+1))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG)) :
    ∀ N, fixedMul (GF := GF) (hG := hG) N := by
  intro N
  induction N with
  | zero =>
    intro p b F s z x y zs xs ys dx dy hs hx hy hl hN _
    iintro %Φ ⟨#Hpkg, Hp, HF, Hz, Hx, Hy⟩ HΦ
    wp_apply wp_mul_fixed_small wp_alias wp_make wp_mulAddVWW wp_norm wp_basicMul
      p s z x y zs xs ys dx dy hs hx hy hl (by omega)
      $$ [$Hz $Hx $Hy] as %r ⟨%rs, Hz, Hx, Hy, %hr⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro; exact hr
  | succ N ih =>
    exact fixedMul_succ ih (kar N ih) wp_alias wp_make wp_mulAddVWW wp_norm wp_basicMul
      wp_save wp_restore wp_nat wp_addTo

theorem wp_divRecursive_of_fixed
    (mul : ∀ N, fixedMul (GF := GF) (hG := hG) N)
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_subVW : math.big.subVW.spec (GF := GF) (hG := hG))
    (wp_subVV : math.big.subVV.spec (GF := GF) (hG := hG))
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG))
    (wp_divBasic : nat.divBasic.spec (GF := GF) (hG := hG)) :
    recursiveDivision (GF := GF) (hG := hG) := by
  apply wp_divRecursive
  intro N
  exact wp_divRecursiveStep_up_to (paddedMul_of_fixed mul N) wp_norm wp_cmp wp_save wp_restore
    wp_nat wp_subVW wp_subVV wp_addTo wp_divBasic N (by omega)

end Perennial.math.big
