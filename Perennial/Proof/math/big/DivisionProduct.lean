/-
The recursive division trial product uses the low B-1 words of the
divisor. A divisor of up to 81 words still uses schoolbook multiplication.
-/
module

public import Perennial.Proof.math.big.ProductCorrection
public import Perennial.Proof.math.big.StackRelease

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The induction hypothesis needed from multiplication, indexed by the
maximum number of words taken from the second operand. -/
abbrev paddedMul (M : Nat) : Prop :=
  ∀ (p : Loc) (s : GoSlice) (F : IProp GF) (z x y : GoSlice)
    (n : Nat) (xs ys : List w64) (dx dy : DFrac) (a b : w64),
    z.cap = z.len → x.cap = x.len → y.cap = y.len →
    (0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z x.len) →
    (0 ≤ sint.Z b ∧ sint.Z b ≤ sint.Z y.len) →
    sint.nat a + sint.nat b ≤ n → sint.nat b ≤ M →
    (∀ zs : List w64, covers s (iprop(F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys))) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackTop p s ∗ F ∗
        z ↦* List.replicate n (W64 0) ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (z @!! nat.ty @!! go!"mul")) (Val #p))
        (Val #(slice.slice x w64 (W64 0) a))) (Val #(slice.slice y w64 (W64 0) b)))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64,
        stackAfter p s ∗ F ∗ z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜PaddedProduct (GF := GF) (hG := hG) z r rs
          (natValue (xs.take (sint.nat a)) * natValue (ys.take (sint.nat b)))⌝ }}

theorem paddedMul_small [package_sem : math.big.Assumptions]
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG)) :
    paddedMul (GF := GF) (hG := hG) 39 := fun p s F z x y n xs ys dx dy a b hz hx hy ha hb hw hn _ => by
  iintro %Φ ⟨#Hpkg, Htop, HF, Hz, Hx, Hy⟩ HΦ
  wp_apply wp_padded_product_small wp_alias wp_make wp_mulAddVWW wp_norm wp_basicMul
    p z x y n xs ys dx dy a b hz hx hy ha hb hw (by omega)
    $$ [$Hz $Hx $Hy] as %r ⟨%rs, Hz, Hx, Hy, %hr⟩
  iapply HΦ
  iexists rs
  iframe
  isplitl [Htop]
  · unfold stackAfter; ileft; iframe
  ipureintro; exact hr


/-- Combine a normalized recursive estimate with the low divisor words.
Keep all of the scratch storage available for the subsequent correction. -/
theorem wp_trial_product {M : Nat} (mul : paddedMul (GF := GF) (hG := hG) M)
    (p : Loc) (s b : GoSlice) (F : IProp GF) (z q a u v : GoSlice)
    (n : Nat) (qs us vs : List w64) (dq : DFrac) (k : w64) (B : Nat) (U : Int)
    (hz : z.cap = z.len) (hq : q.cap = q.len) (hv : v.cap = v.len)
    (ha : a = slice.slice q w64 (W64 0) a.len ∧ 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z q.len ∧
          natNormalized (qs.take (sint.nat a.len)) ∧
          natValue (qs.take (sint.nat a.len)) = natValue qs)
    (hk : 0 ≤ sint.Z k) (hs : sint.nat k = B-1)
    (hn : n = 3 * vs.length) (hl : qs.length = B+1)
    (hb : B = vs.length / 2) (hmax : vs.length ≤ 2*M+3)
    (he : WideEstimate vs.length B (sint.nat k) U
        (radix (sint.nat k) * natValue (vs.drop (sint.nat k)))
        (natValue (vs.take (sint.nat k))) (natValue qs) (natValue us))
    (hc : divisionFrame s F q u v vs dq) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackTop p b ∗ stackExtension s b z ∗ F ∗
        z ↦* List.replicate n (W64 0) ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs }}
      (App (App (App (Val (z @!! nat.ty @!! go!"mul")) (Val #p))
        (Val #a)) (Val #(slice.slice v w64 (W64 0) k)))
    {{ (r : GoSlice), RET #r; ∃ ps : List w64,
        stackAfter p b ∗ stackExtension s b z ∗ F ∗ z ↦* ps ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs ∗
        ⌜PaddedProduct (GF := GF) (hG := hG) z r ps
            (natValue qs * natValue (vs.take (sint.nat k))) ∧
          Correction U (radix (sint.nat k) * natValue (vs.drop (sint.nat k)))
            (natValue (vs.take (sint.nat k))) 0 (qs.take (sint.nat a.len))
            (ps.take (sint.nat r.len)) us⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, He, HF, Hz, Hq, Hu, Hv⟩ HΦ
  ihave %lv := ownSlice_len $$ Hv
  ihave %lq := ownSlice_len $$ Hq
  let G := iprop(stackExtension s b z ∗ F ∗ u ↦* us)
  have cov : ∀ zs : List w64, covers b (iprop(G ∗ z ↦* zs ∗ q ↦* qs ∗ v ↦*{dq} vs)) := by
    intro zs
    have h := covers_extension s b z _ zs (hc qs us)
    unfold covers G at *
    iintro ⟨⟨He, HF, Hu⟩, Hz, Hq, Hv⟩
    icases h $$ [$He $HF $Hq $Hu $Hv $Hz] with ⟨%ws, Hb, Hback⟩
    iexists ws; iframe Hb
    iintro Hb
    icases Hback $$ Hb with ⟨He, ⟨HF, Hq, Hu, Hv⟩, Hz⟩
    iframe
  ihave HG : G $$ [He HF Hu]
  · unfold G; iframe
  obtain ⟨ea, a0, al, _, av⟩ := ha
  have hw : sint.nat a.len + sint.nat k ≤ n := by
    have := he.cut
    word
  rw [ea, (slice_prefix_len _ _).1]
  wp_apply mul p b G z q v n qs vs _ dq a.len k hz hq hv ⟨a0, al⟩ ⟨hk, by word⟩ hw
    (by omega) cov $$ [$Hp $HG $Hz $Hq $Hv] as %r ⟨%ps, Hp, ⟨He, HF, Hu⟩, Hz, Hq, Hv, %hr⟩
  iapply HΦ
  iexists ps
  iframe
  ipureintro
  rw [← av] at he
  exact ⟨by rw [av] at hr; exact hr, Correction.start he hr.normal hr.result⟩

end Perennial.math.big
