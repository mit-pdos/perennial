/-
The proof of `math/big.nat.divLarge`.
-/
module

public import Perennial.Spec.math.big.nat__divBasic
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.stack__restore
public import Perennial.Spec.math.big.nlz
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.rshVU
public import Perennial.Proof.math.big.RecursiveDivision
public import Perennial.Proof.math.big.LeftShift
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Binary
public import Perennial.Proof.math.big.Backing

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Read the divisor after resizing the remainder buffer. If that buffer
was the divisor and was reused, the divisor is still its prefix. -/
theorem read_prefix (u y : GoSlice) (us ys : List w64) (d : Option DFrac)
    (hl : ys.length = sint.nat y.len) (hb : 0 ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z u.len)
    (ha : d = none → y = slice.slice u w64 (W64 0) y.len ∧ ys = us.take ys.length) :
    (u ↦* us ∗ operand d y ys : IProp GF) ⊢
      y ↦*{d.getD (DFrac.own 1)} ys ∗
        (y ↦*{d.getD (DFrac.own 1)} ys -∗ u ↦* us ∗ operand d y ys) := by
  cases d with
  | some dq =>
    simp only [operand, Option.getD]
    iintro ⟨Hu, Hy⟩
    iframe Hy
    iintro Hy; iframe
  | none =>
    obtain ⟨hy, he⟩ := ha rfl
    rw [hl] at he
    have split := ownSlice_split_all (GF := GF) y.len u (DFrac.own 1) us hb
    rw [← hy, ← he] at split
    simp only [operand, Option.getD]
    iintro ⟨Hu, H⟩
    icases split.1 $$ Hu with ⟨Hy, Htail⟩
    iframe Hy
    iintro Hy
    iframe H
    iapply split.2; iframe

variable [package_sem : math.big.Assumptions]

/-- Both input reads finish before z is reused for the quotient. -/
abbrev largeDivisionFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (s : GoSlice) (F R K : IProp GF) (z t x y : GoSlice)
    (ts xs ys : List w64) (dx dy : Option DFrac),
    sameInput dx t x ts xs → sameInput dy t y ts ys →
    natNormalized ys → 2 ≤ ys.length → ys.length ≤ xs.length →
    P (natValue ys) → covers s F → (∀ (q : GoSlice) (qs : List w64),
      covers s (iprop(R ∗ backing z q ∗ ownSliceCap w64 q (DFrac.own 1) ∗ q ↦* qs))) →
    (F ⊣⊢ t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ operand dx x xs ∗ operand dy y ys ∗ K) →
    (K ∗ operand dx x xs ∗ operand dy y ys ⊢ R ∗ ∃ zs : List w64,
      z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackTop p s ∗ F }}
      (App (App (App (App (Val (z @!! nat.ty @!! go!"divLarge")) (Val #p)) (Val #t)) (Val #x)) (Val #y))
    {{ (q r : GoSlice), RET (PairV #q #r); ∃ (qs rs : List w64),
        stackAfter p s ∗ R ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ backing z q ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized qs ∧ natNormalized rs ∧ natValue xs = natValue qs * natValue ys + natValue rs ∧
          natValue rs < natValue ys⌝ }}

abbrev largeDivision : Prop := largeDivisionFor (GF := GF) (hG := hG) (fun _ => True)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem wp_divLargeFor {P : Int → Prop}
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_lshVU : math.big.lshVU.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_divBasic : math.big.nat.divBasic.spec (GF := GF) (hG := hG))
    (wp_rshVU : math.big.rshVU.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (recursive : ∀ ys, natNormalized ys → P (natValue ys) → 40 ≤ ys.length → recursiveDivision (GF := GF) (hG := hG)) :
    largeDivisionFor (GF := GF) (hG := hG) P :=
    fun p s F R K z t x y ts xs ys dx dy ax ay ny hn hl ok cf cr hf finish => by
  wp_start as ⟨Hp, HF⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  iunfold stackTop at Hp
  icases Hp with ⟨Hp, Hcap⟩
  wp_apply wp_save p s $$ Hp as Hp
  icases hf.1 $$ HF with ⟨Ht, Htc, Hx, Hy, Hz⟩
  ihave %hx := operand_info t x ts xs dx ax $$ [$Ht $Hx]
  ihave %hy := operand_info t y ts ys dy ay $$ [$Ht $Hy]
  unfold maxAddr at hx hy
  icases (half_words t ts).1 $$ Ht with ⟨Ht, Ht'⟩
  icases read_operand t y ts ys dy ay $$ [$Ht $Hy] with ⟨Hy, Hback⟩
  let a := wordAt ys (ys.length-1)
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index y (sint.Z (y.len - W64 1)) ys _ a (by word) $$ [Hy] as Hy
  · iframe; ipureintro
    rw [show (sint.Z (y.len - W64 1)).toNat = ys.length-1 by word]
    unfold a; rw [wordAt_eq _ _ (by omega)]; exact List.getElem?_eq_getElem _
  wp_apply wp_nlz a as %shift %hshift
  icases Hback $$ Hy with ⟨Ht, Hy⟩
  ihave Ht := (half_words t ts).2 $$ [$Ht $Ht']
  ihave HF := hf.2 $$ [$Ht $Htc $Hx $Hy $Hz]
  unfold covers at cf
  icases cf $$ HF with ⟨%ws, Hs, Hframe⟩
  ihave Htop : (stackTop p s : IProp GF) $$ [Hp Hcap]
  · unfold stackTop; iframe
  wp_apply wp_nat p s ws y.len (by omega) (by omega) $$ [$Htop $Hs]
    as %v ⟨%vs, %sb, Hv, -, %hv, Htop, Hs, Hextra⟩
  ihave HF := Hframe $$ Hs
  icases hf.1 $$ HF with ⟨Ht, Htc, Hx, Hy, Hz⟩
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  let n := x.len + W64 1
  wp_apply wp_make_owned wp_make t ts n (by unfold n; word) (.inr (by unfold n; word)) t rfl rfl
    $$ [$Ht $Htc] as %u ⟨%us, Hu, Huc, Ho, -, %hu⟩
  have hu' := hu.1
  unfold n at hu'
  ihave %lu := ownSlice_len $$ Hu
  ihave %wu := ownSlice_wf $$ Hu
  ihave %lv := ownSlice_len $$ Hv
  have hv' := hv.1
  have ly : ys.length = vs.length := by word
  have lx : us.length = xs.length + 1 := by word
  have ha : a ≠ 0 := by
    have he : ys ≠ [] := by intro he; simp [he] at hn
    rw [natNormalized, List.getLast?_eq_some_getLast he, List.getLast_eq_getElem] at ny
    unfold a; rw [wordAt_eq _ _ (by omega)]
    exact fun he => ny (congrArg some he)
  obtain ⟨hs, hlo, hhi⟩ := hshift.resolve_left (fun h => ha h.1)
  have h64 : shift.toNat < 64 := by word
  have bounds := scale_bounds ys shift.toNat (by omega) hlo hhi h64
  icases split_old_words t ts n $$ Ho with ⟨Ho₁, Ho₂⟩
  icases operand_resize t x u ts xs us dx n ax (by unfold n; word) hu.2 $$ [$Hx $Ho₁] with ⟨Hx, %rx⟩
  icases operand_resize t y u ts ys us dy n ay (by unfold n; word) hu.2 $$ [$Hy $Ho₂] with ⟨Hy, %ry⟩
  have py : resizedInput dy t n = none → y = slice.slice u w64 (W64 0) y.len ∧ ys = us.take ys.length :=
    fun h => ⟨resized_prefix _ _ _ _ _ _ _ ay (fun h => (hu.2 h).1) h, (ry h).2⟩
  icases read_prefix u y us ys _ (by word) (by word) py $$ [$Hu $Hy] with ⟨Hy, Hback⟩
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      v_ptr ↦ v ∗ u_ptr ↦ u ∗ uIn_ptr ↦ x ∗ vIn_ptr ↦ y ∗ shift_ptr ↦ shift ∗
      operand dx x xs ∗ operand dy y ys ∗ ∃ (as' bs : List w64), u ↦* as' ∗ v ↦* bs ∗
      ⌜scaledDivisor bs ∧ natValue bs = natValue ys * 2^shift.toNat ∧
        natValue as' = natValue xs * 2^shift.toNat⌝))) $$ [v u uIn vIn shift Hx Hy Hback Hv]
  · wp_if_destruct
    focus
      wp_apply wp_slice_copy v vs y ys _ $$ [$Hv $Hy] as %m ⟨-, Hv, Hy⟩
      rw [← ly, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil]
      have hvn : scaledDivisor ys ∧ natValue ys = natValue ys * 2^0 := by
        exact scaled_words ys ys _ (W64 0) hn rfl bounds (by simp [uint.Z])
    rotate_left
    focus
      have hpos : 0 < shift.toNat ∧ shift.toNat < 64 := by word
      wp_apply wp_lshVU v y y vs ys ys _ shift hv'.symm ly (by omega) hpos
        (fun i w h => .inr ⟨i, h, rfl⟩) $$ [$Hv $Hy] as %c ⟨%bs, Hv, Hy, %he⟩
      ihave %lb := ownSlice_len $$ Hv
      rw [← ly] at he
      have hvn := scaled_words ys bs _ c hn (by word) bounds he
    all_goals
      icases Hback $$ Hy with ⟨Hu, Hy⟩
      ihave Hy := operand_restore dy t y n ys $$ Hy
      rw [ite_eq_left (by word)]
      wp_auto
      have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z u.len := by word
    rotate_left
    focus
      have px : resizedInput dx t n = none → x = slice.slice u w64 (W64 0) x.len ∧ xs = us.take xs.length :=
        fun h => ⟨resized_prefix _ _ _ _ _ _ _ ax (fun h => (hu.2 h).1) h, (rx h).2⟩
      wp_apply wp_shift_copy u x us xs _ _ _ hb (by word) (by word) (by omega) px
        $$ [$Hu $Hx] as %m' ⟨Hu, Hx⟩
      let carry := W64 0
      let rs := xs
      have lr : rs.length = xs.length := rfl
      have heq : natValue rs + radix rs.length * uint.Z carry = natValue xs * 2^0 := by
        simp [rs, carry, uint.Z]
    rotate_left
    focus
      wp_apply wp_shift_left wp_lshVU u x us xs _ _ _ shift hb (by word) (by word)
        (by omega) hpos rx $$ [$Hu $Hx] as %carry ⟨%rs, Hu, Hx, %heq⟩
      obtain ⟨lr, heq⟩ := heq
    all_goals
      simp only [List.take_zero, List.nil_append]
      rw [ite_eq_left (by word)]
      wp_apply wp_store_slice_index u (sint.Z x.len) (rs ++ us.drop (sint.nat x.len)) carry
        $$ [Hu] as Hu
      · iframe; ipureintro; rw [List.length_append, List.length_drop]; word
      ihave Hx := operand_restore dx t x n xs $$ Hx
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp
        (show (us.drop (sint.nat x.len)).length = 1 by rw [List.length_drop]; word)
      have le : (sint.Z x.len).toNat = rs.length := by word
      rw [hw, List.set_append_right _ _ (Nat.le_of_eq le.symm), le, Nat.sub_self]
      iframe
      ipureintro
      exact ⟨rfl, hvn.1, hvn.2, by simpa [natValue_snoc] using heq⟩
  iintro %ret ⟨%he, v, u, uIn, vIn, shift, Hx, Hy, %as', %bs, Hu, Hv, %hscale⟩
  subst ret
  icases finish $$ [$Hz $Hx $Hy] with ⟨HR, %zs, Hz, Hzc⟩
  ihave %wz := ownSlice_wf $$ Hz
  wp_auto
  wp_apply wp_alias z u
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      ∃ (a : GoSlice) (bs : List w64), z_ptr ↦ a ∗ a ↦* bs ∗ ownSliceCap w64 a (DFrac.own 1) ∗ backing z a)))
    $$ [z Hz Hzc]
  · wp_if_destruct
    · isplit; · ipureintro; trivial
      iexists slice.nil, ([] : List w64)
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []; · iapply ownSliceCap_nil
      unfold backing; iright; iexists zs; iframe
    isplit; · ipureintro; trivial
    iexists z, zs
    iframe
    unfold backing; ileft; ipureintro; exact slice_slice_trivial z
  iintro %ret ⟨%he, %w, %ws', z, Hw, Hwc, Hzw⟩
  subst ret
  wp_auto
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  let k := x.len - y.len + W64 1
  wp_apply wp_make_owned wp_make w ws' k (by unfold k; word) (.inr (by unfold k; word)) w rfl rfl
    $$ [$Hw $Hwc] as %q ⟨%qs, Hq, Hqc, Ho, Hoc, %hq⟩
  ihave Hwq := backing.make w q ws' k (fun h => by
    conv => rhs; rw [hq.1]
    exact (hq.2 h).1) $$ [$Ho $Hoc]
  ihave Hzq := backing.trans z w q wz $$ [$Hzw $Hwq]
  ihave %lq := ownSlice_len $$ Hq
  ihave %la := ownSlice_len $$ Hu
  ihave %lb := ownSlice_len $$ Hv
  have hq' := hq.1
  unfold k at hq'
  have lqs : qs.length = xs.length - ys.length + 1 := by word
  have las : as'.length = xs.length + 1 := by word
  have lbs : bs.length = ys.length := by word
  have room : divisionRoom bs.length qs.length (natValue as') := by
    rw [lbs, lqs, hscale.2.2]
    exact divisionRoom.scaled xs ys.length shift.toNat hl h64
  have hfit : natValue as' < radix qs.length * natValue bs := by
    rw [hscale.2.2, hscale.2.1, lqs]
    exact division_fits xs ys shift.toNat hl hn ny
  have hz : natValue (qs.drop (as'.length + 1 - bs.length)) = 0 := by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  let G := iprop(stackExtra s sb v ∗ R ∗ backing z q ∗ ownSliceCap w64 q (DFrac.own 1))
  have hc : divisionFrame sb G q u v bs (DFrac.own 1) := by
    intro qs' us'
    have h := covers_push s sb v _ bs (cr q qs')
    unfold covers at *
    unfold G
    iintro ⟨⟨Hex, HR, Hzq, Hqc⟩, Hq, Hu, Hv⟩
    icases h $$ [$Hex $HR $Hzq $Hqc $Hq $Hv] with ⟨%buf, Hbuf, Hclose⟩
    iexists buf
    iframe Hbuf
    iintro Hbuf
    icases Hclose $$ Hbuf with ⟨Hex, ⟨HR, Hzq, Hqc, Hq⟩, Hv⟩
    iframe
  icases big_of_init $$ Hpkg with ⟨-, -, -, -, -, #Hthreshold⟩
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      q_ptr ↦ q ∗ u_ptr ↦ u ∗ stackAfter p sb ∗ G ∗ v ↦* bs ∗ ∃ (out rem : List w64),
        q ↦* out ∗ u ↦* rem ∗
        ⌜natValue as' = natValue out * natValue bs + natValue rem ∧ natValue rem < natValue bs⌝)))
    $$ [q stk u v Htop Hextra HR Hzq Hqc Hq Hu Hv]
  · wp_if_destruct
    all_goals
      wp_method_call
      wp_auto
      ihave HG : G $$ [Hextra HR Hzq Hqc]
      · unfold G; iframe
    focus
      wp_apply wp_divBasic p sb G q u v qs as' bs _ hscale.1 (by omega) hfit hz (hc _ _)
        $$ [$Htop $HG $Hq $Hu $Hv] as ⟨%out, %rem, Hp, HG, Hq, Hu, Hv, %hdiv⟩
    rotate_left
    focus
      have wp_divRecursive := recursive ys ny ok (by word)
      wp_apply wp_divRecursive p sb G q u v qs as' bs _ hscale.1 (hv.2.1.trans hv.1.symm) room hc
        $$ [$Htop $HG $Hq $Hu $Hv] as ⟨%out, %rem, Hp, HG, Hq, Hu, Hv, %hdiv⟩
    all_goals
      iframe
      ipureintro; exact ⟨rfl, hdiv⟩
  iintro %ret ⟨%he, q, u, Hp, ⟨Hextra, HR, Hzq, Hqc⟩, Hv, %out, %rem, Hq, Hu, %hdiv⟩
  subst ret
  wp_auto
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply wp_norm_owned wp_norm q out $$ [$Hq $Hqc] as %q' ⟨%out', Hq, Hqc, %ho⟩
  ihave Hzq := backing.trans z q q' wz $$ [Hzq]
  · iframe Hzq; unfold backing; ileft; ipureintro; exact ho.1
  ihave %lr := ownSlice_len $$ Hu
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ u_ptr ↦ u ∗
      ∃ rs : List w64, u ↦* rs ∗ ⌜natValue rs = natValue rem / 2^shift.toNat⌝)))
    $$ [Hu u shift]
  · wp_if_destruct
    rotate_left
    · ihave Hnil : (slice.nil ↦* ([] : List w64) : IProp GF) $$ []
      · iapply ownSlice_nil
      wp_apply wp_rshVU u u slice.nil rem rem [] _ shift rfl rfl (by word) (by word)
        (fun i w h => .inl ⟨i, Nat.le_refl _, h, rfl⟩) $$ [$Hu $Hnil] as %c ⟨%rs, Hu, -, %hr⟩
      iframe
      ipureintro; exact ⟨rfl, hr⟩
    iframe
    ipureintro
    simp
  iintro %ret ⟨%he, u, %rs, Hu, %hr⟩
  subst ret
  wp_auto
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply wp_norm_owned wp_norm u rs $$ [$Hu $Huc] as %r' ⟨%rs', Hu, Huc, %hr'⟩
  wp_apply wp_pop wp_restore p s sb v bs $$ [$Hp $Hextra $Hv] as Hp
  iapply HΦ
  iexists out', rs'
  iframe
  ipureintro
  refine ⟨ho.2.2.1, hr'.2.2.1, ?_⟩
  rw [ho.2.2.2, hr'.2.2.2, hr]
  rw [hscale.2.2, hscale.2.1] at hdiv
  exact division_unscale _ _ _ _ _ hdiv.1 hdiv.2

theorem wp_divLarge
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_lshVU : math.big.lshVU.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_divBasic : math.big.nat.divBasic.spec (GF := GF) (hG := hG))
    (wp_rshVU : math.big.rshVU.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_divRecursive : recursiveDivision (GF := GF) (hG := hG)) :
    largeDivision (GF := GF) (hG := hG) :=
  wp_divLargeFor wp_save wp_nat wp_restore wp_nlz wp_make wp_lshVU wp_alias wp_divBasic
    wp_rshVU wp_norm (fun _ _ _ _ => wp_divRecursive)

end Perennial.math.big
