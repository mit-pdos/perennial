/- The two bit loops of nat.expNN use the same square, multiply and reduce step. -/
module

public import Perennial.Proof.math.big.BinaryScan
public import Perennial.Proof.math.big.MontgomeryPower

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def binaryBody [GooseExts] [GoGlobalContext] (stk x m z zz q r v : Loc) : val :=
  let swap : Expr :=
    let: "$r0" := ![nat.ty] #z in
      let: "$r1" := ![nat.ty] #zz in
        do: #zz <-[nat.ty] "$r0" ;;; do: #z <-[nat.ty] "$r1"
  let multiply : Expr :=
    let: "$r0" :=
      let: "$a0" := ![stack.ty.PointerType] #stk in
        let: "$a1" := ![nat.ty] #z in
          let: "$a2" := ![nat.ty] #x in
            ((((MethodResolve nat.ty.PointerType go!"mul") #zz) "$a0") "$a1") "$a2" in
      do: #zz <-[nat.ty] "$r0" ;;; swap
  let reduce : Expr :=
    let: "__p" :=
      let: "$a0" := ![stack.ty.PointerType] #stk in
        let: "$a1" := ![nat.ty] #r in
          let: "$a2" := ![nat.ty] #z in
            let: "$a3" := ![nat.ty] #m in
              (((((MethodResolve nat.ty.PointerType go!"div") #zz) "$a0") "$a1") "$a2") "$a3" in
      let: "$ret0" := (Fst (Var "__p")) in
        let: "$ret1" := (Snd (Var "__p")) in
          let: "$r0" := "$ret0" in
            let: "$r1" := "$ret1" in
              do: #zz <-[nat.ty] "$r0" ;;;
              do: #r <-[nat.ty] "$r1" ;;;
              let: "$r0" := ![nat.ty] #q in
                let: "$r1" := ![nat.ty] #z in
                  let: "$r2" := ![nat.ty] #zz in
                    let: "$r3" := ![nat.ty] #r in
                      do: #zz <-[nat.ty] "$r0" ;;;
                      do: #r <-[nat.ty] "$r1" ;;;
                      do: #q <-[nat.ty] "$r2" ;;;
                      do: #z <-[nat.ty] "$r3"
  glv(λ: <>,
    let: "$r0" :=
      let: "$a0" := ![stack.ty.PointerType] #stk in
        let: "$a1" := ![nat.ty] #z in
          (((MethodResolve nat.ty.PointerType go!"sqr") #zz) "$a0") "$a1" in
      do: #zz <-[nat.ty] "$r0" ;;;
      let: "$r0" := ![nat.ty] #z in
      let: "$r1" := ![nat.ty] #zz in
      do: #zz <-[nat.ty] "$r0" ;;; do: #z <-[nat.ty] "$r1" ;;;
      (if: (Convert go.untypedBool go.bool) (⟨go.bool⟩!
        ((![Word.ty] #v &⟨Word.ty⟩ (Convert go.untypedInt Word.ty) #(9223372036854775808 : Int))
          =⟨Word.ty⟩ #(W64 0))) then multiply else do: #()) ;;;
      (if: (Convert go.untypedBool go.bool) (⟨go.bool⟩!
        ((let: "$a0" := ![nat.ty] #m in ((FuncResolve go.len [nat.ty]) #()) "$a0")
          =⟨go.int⟩ #(W64 0))) then reduce else do: #()) ;;;
      do: #v <-[Word.ty] ![Word.ty] #v <<⟨Word.ty⟩ (Convert go.untypedInt go.uint64) #(1 : Int))

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def binaryPair (z zz : Loc) (X M : Int) (e : Nat) : IProp GF :=
  iprop(∃ (s t : GoSlice) (ss ts : List w64), z ↦ s ∗ zz ↦ t ∗ s ↦* ss ∗
    ownSliceCap w64 s (DFrac.own 1) ∗ t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗
    ⌜natNormalized ss ∧ natValue ss % M = X^e % M⌝)

def binaryState (z zz q r : Loc) (X M : Int) (e : Nat) : IProp GF :=
  iprop(∃ (s t a b : GoSlice) (ss ts us vs : List w64), z ↦ s ∗ zz ↦ t ∗ q ↦ a ∗ r ↦ b ∗
    s ↦* ss ∗ ownSliceCap w64 s (DFrac.own 1) ∗ t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗
    a ↦* us ∗ ownSliceCap w64 a (DFrac.own 1) ∗ b ↦* vs ∗ ownSliceCap w64 b (DFrac.own 1) ∗
    ⌜natNormalized ss ∧ natValue ss % M = X^e % M ∧ (e ≠ 1 → natValue ss = X^e % M) ∧
      (natValue ss = X ∨ natValue ss = X^e % M)⌝)

abbrev binaryMul (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (n : w64) (z x y : GoSlice) (zs xs ys : List w64) (dx dy : Option DFrac),
    sameInput dx z x zs xs → sameInput dy z y zs ys →
    natNormalized ys → P (natValue ys) →
    magnitudeMulAt (GF := GF) (hG := hG) p n z x y zs xs ys dx dy

abbrev binarySqr (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (n : w64) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac),
    sameInput dx z x zs xs →
    natNormalized xs → P (natValue xs) →
    magnitudeSqrAt (GF := GF) (hG := hG) p n z x zs xs dx

structure BinaryBound (P : Int → Prop) (x m : Int) (target : Nat) : Prop where
  base : P x
  modulus : P m
  power : m = 0 → ∀ e ≤ target, P (x^e)

theorem BinaryBound.prefix {P : Int → Prop} {x m : Int} {e target : Nat}
    (h : BinaryBound P x m target) (le : e ≤ target) : BinaryBound P x m e :=
  ⟨h.base, h.modulus, fun hm i hi => h.power hm i (Nat.le_trans hi le)⟩

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 1500000 in
theorem wp_binaryBody {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (mul : binaryMul (GF := GF) (hG := hG) P)
    (sqr : binarySqr (GF := GF) (hG := hG) P)
    (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (stk_ptr x_ptr m_ptr z_ptr zz_ptr q_ptr r_ptr v_ptr p : Loc) (sn : w64)
    (x m : GoSlice) (xs ms : List w64) (dx dm : DFrac) (v : w64) (e : Nat) (nx : natNormalized xs) (nm : natNormalized ms)
    (bound : BinaryBound P (natValue xs) (natValue ms) e) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗ stk_ptr ↦ p ∗
       x_ptr ↦ x ∗ m_ptr ↦ m ∗ v_ptr ↦ v ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ m ↦*{dm} ms ∗
       binaryState z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms) e }}
      (App (Val (binaryBody stk_ptr x_ptr m_ptr z_ptr zz_ptr q_ptr r_ptr v_ptr)) (Val #()))
    {{ RET executeVal; optionalStack p sn ∗ stk_ptr ↦ p ∗ x_ptr ↦ x ∗ m_ptr ↦ m ∗
       v_ptr ↦ (v <<< W64 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ m ↦*{dm} ms ∗
       binaryState z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms) (e*2+highBit v) }} := by
  iintro %Φ ⟨#Hpkg, Hp, stk, x, m, v, Hx, Hxc, Hm, H⟩ HΦ
  iunfold binaryState at H
  icases H with ⟨%s, %t, %a, %b, %ss, %ts, %us, %vs, z, zz, q, r, Hs, Hsc, Ht, Htc, Ha, Hac,
    Hb, Hbc, %ns, %hs, -, %reduced⟩
  unfold binaryBody
  wp_auto
  wp_method_call
  wp_auto
  have small : P (natValue ss) := by
    rcases reduced with he | he
    · rw [he]; exact bound.base
    rw [he]
    by_cases hm : natValue ms = 0
    · rw [hm, Int.emod_zero]; exact bound.power hm _ (Nat.le_refl _)
    have := natValue_nonneg ms
    exact down _ _ (Int.le_of_lt (Int.emod_lt_of_pos _ (by omega))) bound.modulus
  have sq := sqr p sn t s ts ss (some (DFrac.own 1)) (by simp [sameInput]) ns small
  simp only [magnitudeSqrAt, productOperand] at sq
  wp_apply sq $$ [$Hp $Ht $Htc $Hs $Hsc] as %t' ⟨%ts', Hp, Ht, Htc, ⟨Hs, Hsc⟩, %nt, %ht⟩
  let X := natValue xs
  let M := natValue ms
  have hv : natValue ts' % M = X^(e*2) % M := by
    unfold M X
    rw [ht, Int.mul_emod, hs, ← Int.mul_emod, ← Int.pow_add, Nat.mul_two]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ optionalStack p sn ∗ stk_ptr ↦ p ∗
      x_ptr ↦ x ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ binaryPair z_ptr zz_ptr X M (e*2+highBit v))))
    $$ [Hp stk x Hx Hxc z zz Hs Hsc Ht Htc]
  · wp_if_destruct
    · rw [(highBit_test v).mp Hif, Nat.add_zero]
      iframe Hp stk x Hx Hxc
      unfold binaryPair
      iexists t', s, ts', ss
      iframe; ipureintro; exact ⟨nt, hv⟩
    have hb' : highBit v = 1 := by
      have hn := mt (highBit_test v).mpr Hif
      have := v.isLt
      unfold highBit at *
      omega
    wp_method_call
    wp_auto
    have call := mul p sn s t' x ss ts' xs (some (DFrac.own 1)) (some dx)
      (by simp [sameInput]) (by simp [sameInput]) nx bound.base
    simp only [magnitudeMulAt, productOperand] at call
    wp_apply call $$ [$Hp $Hs $Hsc $Ht $Htc $Hx $Hxc]
      as %s' ⟨%ss', Hp, Hs, Hsc, ⟨Ht, Htc⟩, ⟨Hx, Hxc⟩, %ns', %hs'⟩
    iframe Hp stk x Hx Hxc
    isplitr
    · ipureintro; rfl
    unfold binaryPair
    iexists s', t', ss', ts'
    iframe; ipureintro; refine ⟨ns', ?_⟩
    rw [hs', hb', Int.pow_succ, Int.mul_emod, hv, ← Int.mul_emod]
  iintro %ret ⟨%hr, Hp, stk, x, Hx, Hxc, Hpair⟩
  subst ret
  iunfold binaryPair at Hpair
  icases Hpair with ⟨%d, %f, %ds, %fs, z, zz, Hd, Hdc, Hf, Hfc, %nd, %hd⟩
  ihave %lm := ownSlice_len $$ Hm
  wp_auto
  wp_if_destruct
  · have hm : ms = [] := List.eq_nil_of_length_eq_zero (by word)
    have hm0 : M = 0 := by unfold M; rw [hm]; rfl
    iapply HΦ
    iframe Hp stk x m v Hx Hxc Hm
    unfold binaryState
    iexists d, f, a, b, ds, fs, us, vs
    iframe; ipureintro; refine ⟨nd, hd, ?_⟩
    rw [hm0, Int.emod_zero] at hd
    rw [hm]
    exact ⟨fun _ => hd, Or.inr hd⟩
  have ne : ms ≠ [] := by
    intro hz
    simp only [hz, List.length_nil] at lm
    word
  wp_method_call
  wp_auto
  have frame := division_frame (GF := GF) f b d m fs vs ds ms (some (DFrac.own 1)) (some dm)
    (by simp [divisionAlias]) (by simp [divisionAlias])
  have call := div p sn _ _ _ _ _ _ _ _ nd nm ne bound.modulus frame
  simp only [operand] at call
  wp_apply call $$ [$Hp $Hf $Hfc $Hb $Hbc $Hd $Hm]
    as %u %w ⟨%qs, %rs, Hp, ⟨Hd, Hm⟩, Hu, Huc, -, Hw, Hwc, -, %nr, %eq, %lt⟩
  iapply HΦ
  iframe Hp stk x m v Hx Hxc Hm
  unfold binaryState
  iexists w, a, u, d, rs, us, qs, ds
  iframe; ipureintro
  have val : natValue rs = X^(e*2+highBit v) % M := by
    rw [← hd, eq, Int.add_comm, Int.mul_comm]
    unfold M
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (natValue_nonneg _) lt]
  exact ⟨nr, by rw [val, Int.emod_emod], fun _ => val, Or.inr val⟩

end Perennial.math.big
