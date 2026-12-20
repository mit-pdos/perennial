/- Construct powers of the base and reuse the decimal table under its mutex. -/
module

public import Perennial.Proof.math.big.DivisorPower
public import Perennial.Proof.math.big.DivisorFacts
public import Perennial.Proof.math.big.DivisorSlots
public import Perennial.Spec.math.big.mulAddVWW
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev divisorPowers (recursive : Bool) (b : w64) : Prop :=
  ∀ (p : Loc) (sn m n bb : w64), 2 ≤ b.toNat → b.toNat ≤ 62 →
    0 < n.toNat → bb.toNat = b.toNat ^ n.toNat → (recursive = false → sint.Z m ≤ 8) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn }}
      (App (App (App (App (App (Val (@! divisors)) (Val #p)) (Val #m))
        (Val #b)) (Val #n)) (Val #bb))
    {{ (t : GoSlice), RET #t; optionalStack p sn ∗ ∃ ds : List divisor,
       conversionTable t b.toNat ds ∗ ⌜ds = [] ∨ recursive = false → t = slice.nil⌝ }}

theorem wp_leafDivisors (b : w64) :
    divisorPowers (GF := GF) (hG := hG) false b := fun p sn m n bb _ _ _ _ small => by
  wp_start as Hp
  icases all_of_init $$ Hpkg with ⟨-,%two,%ed,%es,-,-,-,-,-,#Hleaf,%γ,#Hmutex⟩
  wp_auto
  wp_if_destruct
  · iapply HΦ; iframe Hp; iexists ([] : List divisor)
    unfold conversionTable
    isplit
    · isplit
      · iapply ownSlice_nil
      imodintro; iintro %i %d %get; simp at get
    ipureintro; exact fun _ => rfl
  have := small rfl
  word

/-- The promotion wrappers that Goose currently emits only for named structs. -/
def cacheMethod (method : GoString) : val :=
  LamV "$r" (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType sync.Mutex.ty) method)))
    (App (Val (GoInstruction (StructFieldRef «struct#e2440350».underlying go!"Mutex"))) (Var "$r")))

/-- Only base ten reaches the promoted methods of the anonymous cache. -/
def cacheMethods : Prop :=
  MethodUnfold (go.GoType.PointerType «struct#e2440350».underlying)
    go!"Lock" (cacheMethod go!"Lock") ∧
  MethodUnfold (go.GoType.PointerType «struct#e2440350».underlying)
    go!"Unlock" (cacheMethod go!"Unlock")

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
theorem wp_divisors (b : w64) (cache : b = W64 10 → cacheMethods (sem := sem))
    (power : magnitudePower (GF := GF) (hG := hG) 1)
    (square : magnitudeSqr (GF := GF) (hG := hG))
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (bits : nat.bitLen.spec (GF := GF) (hG := hG))
    (mulAdd : mulAddVWW.spec (GF := GF) (hG := hG))
    (lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    divisorPowers (GF := GF) (hG := hG) true b := fun p sn m n bb lo hi pos pow _ => by
  wp_start as Hp
  icases all_of_init $$ Hpkg with ⟨-,%two,%ed,%es,-,-,-,-,-,#Hleaf,%γ,#Hmutex⟩
  wp_auto
  wp_if_destruct
  · iapply HΦ; iframe Hp; iexists ([] : List divisor)
    unfold conversionTable
    isplit
    · isplit
      · iapply ownSlice_nil
      imodintro; iintro %i %d %get; simp at get
    ipureintro; exact fun _ => rfl
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
    ∃ k : w64, k_ptr ↦ k ∗ ⌜1 ≤ sint.Z k ∧ sint.Z k ≤ 64⌝))) $$ [k words m]
  · ihave HI : (∃ k w : w64, "k" ∷ k_ptr ↦ k ∗ "words" ∷ words_ptr ↦ w ∗ "m" ∷ m_ptr ↦ m ∗
        "%hk" ∷ ⌜1 ≤ sint.Z k ∧ sint.Z k ≤ 64⌝ : IProp GF) $$ [k words m]
    · iexists W64 1,W64 8; iframe; ipureintro; decide
    wp_for HI
    by_cases more : sint.Z w < sint.Z (BitVec.sshiftRight' m (W64 1))
    case neg =>
      rw [decide_eq_false more]; wp_auto; cleanup_bool_decide
      iframe; ipureintro; exact hk
    rw [decide_eq_true more]; wp_auto; cleanup_bool_decide
    by_cases next : sint.Z k < sint.Z (W64 64)
    · rw [decide_eq_true next,ite_eq_left rfl]; wp_auto
      wp_for_post; iframe
      iexists k+W64 1,w <<< W64 1; iframe; ipureintro; word
    rw [decide_eq_false next,ite_eq_right (by decide),ite_eq_right (by decide)]
    iframe; ipureintro; exact hk
  iintro %ret ⟨%he,%k,k,%hk⟩; subst ret; wp_auto
  wp_bind (If _ _ _)
  let mutex := structFieldRef «struct#e2440350» go!"Mutex" (globalAddr cacheBase10)
  let full10 := decimalTable (sem := sem)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ k_ptr ↦ k ∗
    ∃ (full : GoSlice) (ds : List divisor), table_ptr ↦ slice.slice full divisor (W64 0) k ∗
      conversionTable (published (sem := sem) full ds) b.toNat ds ∗ unused full ds.length ∗
      (if b = W64 10 then iprop(⌜full = full10⌝ ∗ sync.ownMutex γ mutex) else iprop(True)) ∗
      ⌜sint.Z k ≤ sint.Z full.len ∧ ds.length ≤ full.len.toNat⌝))) $$ [k table]
  · by_cases dec : b = W64 10
    · haveI := (cache dec).1
      rw [decide_eq_true dec]; wp_auto
      wp_method_call; unfold cacheMethod; wp_auto
      wp_apply lock γ mutex decimalCache $$ [$Hmutex] as ⟨Hlock,Hcache⟩
      iunfold decimalCache at Hcache
      icases Hcache with ⟨%ds,%le,Htable,Hunused⟩
      rw [ite_eq_left (by word)]; wp_auto
      iframe k; isplit; · ipureintro; rfl
      iexists full10,ds
      unfold published unused
      rw [ite_eq_left dec,dec,show (W64 10).toNat = 10 by decide]
      iframe
      ipureintro; exact ⟨rfl,hk.2,le⟩
    rw [decide_eq_false dec]; wp_auto
    iapply wp_fupd
    wp_apply wp_slice_make2 (V := divisor) k as %t ⟨Ht,-⟩
    · ipureintro; word
    ihave %lt := ownSlice_len $$ Ht
    rw [List.length_replicate] at lt
    have eq : t.len = k := by word
    icases (ownSlice_split_all (W64 0) t (DFrac.own 1) _ ⟨by decide,lt.2⟩).1 $$ Ht with ⟨Hstart,Hrest⟩
    simp only [show sint.nat (W64 0) = 0 by decide,List.take_zero,List.drop_zero]
    ipersist Hstart
    imodintro
    iframe k
    iexists t,([] : List divisor)
    rw [ite_eq_right dec]
    rw [show slice.slice t divisor (W64 0) k = t by rw [← eq,← slice_slice_trivial]]
    iframe table
    isplitr [Hrest]
    · unfold conversionTable published
      simp only [List.length_nil,Int.natCast_zero]
      isplit; · iexact Hstart
      imodintro; iintro %j %d %get; simp at get
    unfold unused; simp only [List.length_nil,Int.natCast_zero,Nat.sub_zero,
      show t.len.toNat = sint.nat k by word]
    iframe; ipureintro; word

  iintro %ret ⟨%he,k,%full,%ds,table,#Hpre,Hrest,Hlock,%cap⟩; subst ret; wp_auto
  let t := slice.slice full divisor (W64 0) k
  have tl : t.len = k := (slice_prefix_len _ _).1
  have nn : 0 ≤ sint.Z full.len := by omega
  have addr (i : Int) : sliceIndexRef divisor i (slice.slice full divisor (W64 0) k) = sliceIndexRef divisor i full := by
    simp only [sliceIndexRef,slice.slice,show sint.Z (W64 0) = 0 by decide,go.arrayIndexRef_0]
  rw [ite_eq_left (show 0 ≤ sint.Z (k-W64 1) ∧ sint.Z (k-W64 1) < sint.Z (k-W64 0) by word),addr]

  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ optionalStack p sn ∗ table_ptr ↦ t ∗ b_ptr ↦ b ∗
    ∃ xs : List divisor, conversionTable (published (sem := sem) full xs) b.toNat xs ∗
      unused full xs.length ∗ ⌜k.toNat ≤ xs.length ∧ xs.length ≤ full.len.toNat⌝)))
    $$ [Hp table Hrest k stk b bb ndigits]
  · by_cases hit : k.toNat ≤ ds.length
    · icases conversionTable.load full b.toNat ds (k-W64 1) (by word) $$ Hpre
        with ⟨%d,%ws,Hd,-,-,%hd⟩
      have nz : d.ndigits' ≠ W64 0 := by have := hd.digits; word
      iStructNamed Hd
      wp_auto
      rw [decide_eq_false nz]; wp_auto
      iframe; isplit; · ipureintro; rfl
      iframe Hpre; ipureintro; exact ⟨hit,cap.2⟩
    icases unused.peek full ds.length (k-W64 1) nn (by word) $$ Hrest with ⟨Hd,Hput⟩
    wp_auto
    ihave Hrest := Hput $$ Hd
    ihave HI : (∃ (i : w64) (xs : List divisor) (l : GoSlice),
      "Hp" ∷ optionalStack p sn ∗ "table" ∷ table_ptr ↦ t ∗ "k" ∷ k_ptr ↦ k ∗ "i" ∷ i_ptr ↦ i ∗
      "stk" ∷ stk_ptr ↦ p ∗ "b" ∷ b_ptr ↦ b ∗ "bb" ∷ bb_ptr ↦ bb ∗ "n" ∷ ndigits_ptr ↦ n ∗
      "larger" ∷ larger_ptr ↦ l ∗
      "#Hxs" ∷ conversionTable (published (sem := sem) full xs) b.toNat xs ∗
      "Hrest" ∷ unused full xs.length ∗
      "%idx" ∷ ⌜i.toNat ≤ xs.length ∧ xs.length ≤ k.toNat⌝ : IProp GF)
        $$ [Hp table k i stk b bb ndigits larger Hrest]
    · iexists W64 0,ds,slice.nil
      iframe Hpre; iframe
      ipureintro; word
    wp_for HI
    by_cases next : sint.Z i < sint.Z k
    case neg =>
      rw [decide_eq_false next]; first | rw [if_decide_false_eq_true,if_decide_eq] | rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      iframe; iframe Hxs; ipureintro; word
    rw [decide_eq_true next]; first | rw [if_decide_eq] | rw [ite_eq_left rfl]
    wp_auto

    rw [ite_eq_left (by word),addr]
    by_cases exists' : i.toNat < xs.length
    · icases conversionTable.load full b.toNat xs i (by word) $$ Hxs
        with ⟨%d,%ws,Hd,-,-,%hd⟩
      have nz : d.ndigits' ≠ W64 0 := by have := hd.digits; word
      iStructNamed Hd
      wp_auto
      rw [decide_eq_false nz]; wp_auto
      wp_for_post; iframe
      iexists i+W64 1,xs,l
      iframe Hxs; iframe; ipureintro; word
    have atEnd : i.toNat = xs.length := by omega
    have ilt : xs.length < full.len.toNat := by word
    icases unused.first full xs.length nn ilt $$ Hrest with ⟨Hslot,Hrest,Hput⟩
    rw [show (xs.length:Int) = sint.Z i by word]
    rw [show zero_val divisor = divisor.mk slice.nil (W64 0) (W64 0) by rfl]
    wp_auto
    let ptr := sliceIndexRef divisor (sint.Z i) full
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ optionalStack p sn ∗
      table_ptr ↦ t ∗ i_ptr ↦ i ∗ stk_ptr ↦ p ∗ bb_ptr ↦ bb ∗ ndigits_ptr ↦ n ∗
      ∃ (s : GoSlice) (ws : List w64) (e : w64), ptr ↦ divisor.mk s (W64 0) e ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ ⌜DivisorPower b.toNat xs.length e ws⌝)))
      $$ [Hp table i stk bb n Hslot]
    · by_cases zero : i = W64 0
      · rw [decide_eq_true zero]; wp_auto
        wp_apply wp_expWW power setWord p sn slice.nil [] bb (W64 8)
          $$ [$Hp] as %s ⟨%ws,Hp,Hw,Hwc,%hw⟩
        · isplitr
          · iapply ownSlice_nil
          iapply ownSliceCap_nil
        rw [ite_eq_left (by word),addr,show sint.Z (W64 0) = sint.Z i by rw [zero]]; wp_auto
        rw [ite_eq_left (by word),addr,show sint.Z (W64 0) = sint.Z i by rw [zero]]; wp_auto
        iframe; isplit; · ipureintro; rfl
        ipureintro
        rw [show xs.length = 0 by word]; exact DivisorPower.start bb n pow pos hw.1 hw.2
      rw [decide_eq_false zero]; wp_auto
      rw [ite_eq_left (by word),addr]
      icases conversionTable.load full b.toNat xs (i-W64 1) (by word) $$ Hxs
        with ⟨%d,%ws,Hd,#Hw,#Hwc,%hd⟩
      iStructNamed Hd
      wp_auto
      have call := square p sn slice.nil d.bbb' [] ws (some DFrac.discard) (by simp [sameInput])
      simp only [magnitudeSqrAt, productOperand] at call
      wp_apply call $$ [$Hp $Hw $Hwc] as %s ⟨%us,Hp,Hu,Huc,-,%he⟩
      · isplitr
        · iapply ownSlice_nil
        iapply ownSliceCap_nil
      rw [ite_eq_left (by word),addr]; wp_auto
      rw [ite_eq_left (by word),addr]; wp_auto
      rw [ite_eq_left (by word),addr]; wp_auto
      iframe; isplit; · ipureintro; rfl
      ipureintro
      rw [show xs.length = (i-W64 1).toNat+1 by word]; exact hd.square he.1 he.2
    iintro %ret ⟨%he,Hp,table,i,stk,bb,n,%s,%ws,%e,Hslot,Hw,Hwc,%pow0⟩; subst ret; wp_auto
    rw [ite_eq_left (by word),addr]; wp_auto
    have copy := set slice.nil [] s ws (some (DFrac.own 1)) (by simp [sameInput]) slice.nil rfl rfl
    simp only [operand] at copy
    wp_apply copy $$ [$Hw] as %v ⟨Hl,Hlc,-,Hw⟩

    · isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    wp_bind (App (App (App (Val doFor) _) _) _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ table_ptr ↦ t ∗
      i_ptr ↦ i ∗ b_ptr ↦ b ∗ larger_ptr ↦ v ∗ ∃ (z : GoSlice) (us ys : List w64) (m : w64),
      ptr ↦ divisor.mk z (W64 0) m ∗ z ↦* us ∗ ownSliceCap w64 z (DFrac.own 1) ∗
      v ↦* ys ∗ ownSliceCap w64 v (DFrac.own 1) ∗ ⌜DivisorPower b.toNat xs.length m us⌝)))
      $$ [table i b larger Hslot Hw Hwc Hl Hlc]
    · ihave HJ : (∃ (z : GoSlice) (us : List w64) (m : w64),
        "table" ∷ table_ptr ↦ t ∗ "i" ∷ i_ptr ↦ i ∗ "b" ∷ b_ptr ↦ b ∗ "larger" ∷ larger_ptr ↦ v ∗
        "Hslot" ∷ ptr ↦ divisor.mk z (W64 0) m ∗ "Hw" ∷ z ↦* us ∗
        "Hwc" ∷ ownSliceCap w64 z (DFrac.own 1) ∗ "Hl" ∷ v ↦* us ∗
        "Hlc" ∷ ownSliceCap w64 v (DFrac.own 1) ∗
        "%step" ∷ ⌜DivisorPower b.toNat xs.length m us⌝ : IProp GF)
        $$ [table i b larger Hslot Hw Hwc Hl Hlc]
      · iexists s,ws,e; iframe; ipureintro; exact pow0
      wp_for HJ
      ihave %orig := ownSlice_len $$ Hl
      have call := mulAdd v v us us (DFrac.own 1) b (W64 0) rfl (fun _ => rfl)
      simp only [otherWords,↓reduceIte] at call
      wp_apply call $$ [$Hl] as %c ⟨%ys,Hl,-,%hc⟩
      ihave %after := ownSlice_len $$ Hl
      by_cases carry : c = W64 0
      case neg =>
        rw [decide_eq_false carry,if_decide_false_eq_true,if_decide_eq]
        iframe table i b larger
        iexists z,us,ys,m; iframe; ipureintro; exact step
      rw [decide_eq_true carry,if_decide_eq]; wp_auto
      rw [ite_eq_left (by word),addr]; wp_auto
      wp_method_call; wp_auto
      have cp := set z us v ys (some (DFrac.own 1)) (by simp [sameInput]) z rfl rfl
      simp only [operand] at cp
      wp_apply cp $$ [$Hw $Hwc $Hl] as %z' ⟨Hw,Hwc,-,Hl⟩
      rw [ite_eq_left (by word),addr]; wp_auto
      rw [ite_eq_left (by word),addr]; wp_auto
      rw [ite_eq_left (by word),addr]; wp_auto
      wp_for_post; iframe; iexists z',ys,m+W64 1
      iframe; ipureintro
      apply step.inc lo (by omega)
      rw [carry,show uint.Z (W64 0) = 0 by rfl,Int.mul_zero,Int.add_zero,Int.add_zero] at hc
      rw [hc,Int.toNat_mul (natValue_nonneg _) (by word)]; rfl
    iintro %ret ⟨%he,table,i,b,larger,%z,%us,%ys,%m,Hslot,Hw,Hwc,Hlarger,Hcap,%step⟩
    subst ret; wp_auto
    rw [ite_eq_left (by word),addr]; wp_auto
    wp_method_call; wp_auto
    iapply wp_fupd
    wp_apply bits z us _ step.normal $$ [$Hw] as %bl ⟨Hw,%hbl⟩
    rw [ite_eq_left (by word),addr]; wp_auto
    let d := divisor.mk z bl m
    ihave Hlast := Hput $$ %d Hslot
    rw [show W64 (sint.Z i) = W64 (xs.length:Int) by word]
    ipersist Hlast
    ipersist Hw
    ipersist Hwc
    ihave #Hnew := conversionTable.snoc full b.toNat xs d us (by word) (step.entry lo z bl hbl)
      $$ [$Hxs $Hlast $Hw $Hwc]
    imodintro
    wp_for_post; iframe
    iexists i+W64 1,xs++[d],v
    rw [List.length_append,List.length_singleton]
    iframe Hnew; iframe; ipureintro; word
  iintro %ret ⟨%he,Hp,table,b,%xs,#Hxs,Hrest,%bounds⟩; subst ret; wp_auto
  have len : (published (sem := sem) full xs).len = W64 xs.length := (slice_prefix_len _ _).1
  ihave #Hout := conversionTable.take _ b.toNat xs k (by rw [len]; word) $$ Hxs
  unfold published at *
  rw [slice_slice_zero full (W64 xs.length) (W64 0) k (by decide)]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝))) $$ [Hlock Hrest]
  · by_cases ten : b = W64 10
    · haveI := (cache ten).2
      rw [decide_eq_true ten,ite_eq_left ten]
      icases Hlock with ⟨%eq,Hlock⟩
      wp_auto; wp_method_call; unfold cacheMethod; wp_auto
      wp_apply unlock γ mutex decimalCache $$ [$Hmutex $Hlock Hrest]
      · inext
        unfold decimalCache
        iexists xs
        rw [eq,ten,show (W64 10).toNat = 10 by decide]
        unfold unused
        iframe Hxs; isplit; · ipureintro; rw [eq] at bounds; exact bounds.2
        rw [show full10.len = W64 64 by rfl,show (W64 64).toNat = 64 by decide]
        iexact Hrest
      ipureintro; rfl
    rw [decide_eq_false ten]; wp_auto; ipureintro; rfl
  iintro %ret %he; subst ret; wp_auto
  iapply HΦ; iframe Hp; iexists xs.take (sint.nat k)
  iframe Hout; ipureintro
  rintro (empty | h)
  rotate_left
  · contradiction
  have := congrArg List.length empty
  rw [List.length_take,List.length_nil] at this
  word

end Perennial.math.big
