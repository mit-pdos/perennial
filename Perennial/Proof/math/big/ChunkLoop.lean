/- The unequal-length multiplication loop in nat.mul. -/
module

public import Perennial.Proof.math.big.ChunkMultiply
public import Perennial.Golang.Theory.MinMax

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def chunkLoop [GooseExts] [GoGlobalContext] (i m n stk x y z t : Loc) : Expr :=
  App (App (App (Val doFor)
    (Val glv(λ: <>, ![go.int] #i <⟨go.int⟩ ![go.int] #m)))
    (Val glv(λ: <>,
      let: "$r0" :=
        let: "$a0" := ![stack.ty.PointerType] #stk in
          let: "$a1" :=
            let: "$s" := ![nat.ty] #x in
              (Slice nat.ty) (("$s", ![go.int] #i),
                let: "$a0" := ![go.int] #i +⟨go.int⟩ ![go.int] #n in
                  let: "$a1" :=
                    let: "$a0" := ![nat.ty] #x in ((FuncResolve go.len [nat.ty]) #()) "$a0" in
                    (((FuncResolve go.min [go.int, go.int]) #()) "$a0") "$a1") in
            let: "$a2" := ![nat.ty] #y in
              ((((MethodResolve nat.ty.PointerType go!"mul") #t) "$a0") "$a1") "$a2" in
        do: #t <-[nat.ty] "$r0" ;;;
          do: (let: "$a0" :=
              let: "$s" := ![nat.ty] #z in
                (Slice nat.ty) (("$s", ![go.int] #i), ((FuncResolve go.len [nat.ty]) #()) "$s") in
            let: "$a1" := ![nat.ty] #t in (((FuncResolve addTo []) #()) "$a0") "$a1"))))
    (Val glv(λ: <>, do: #i <-[go.int] ![go.int] #i +⟨go.int⟩ ![go.int] #n))

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 1800000 in
theorem wp_chunkLoop {N : Nat} (mul : fixedMul (GF := GF) (hG := hG) N)
    (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (i_ptr m_ptr n_ptr stk_ptr x_ptr y_ptr z_ptr t_ptr p : Loc)
    (s b : GoSlice) (F : IProp GF) (z x y t : GoSlice)
    (zs xs ys ts : List w64) (dx dy : DFrac)
    (frame : ProductFrame s F z x y xs ys dx dy)
    (ht : t.cap = t.len) (lt : ts.length = 2*ys.length) (hn : 2*ys.length ≤ N)
    (hz : zs.length = xs.length + ys.length)
    (he : natValue zs = natValue (xs.take ys.length) * natValue ys) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.math.big -∗
      i_ptr ↦ y.len -∗ m_ptr ↦ x.len -∗ n_ptr ↦ y.len -∗ stk_ptr ↦ p -∗
      x_ptr ↦ x -∗ y_ptr ↦ y -∗ z_ptr ↦ z -∗ t_ptr ↦ t -∗ stackAfter p b -∗
      stackExtension s b t -∗ F -∗ z ↦* zs -∗ x ↦*{dx} xs -∗ y ↦*{dy} ys -∗ t ↦* ts -∗
      WP (chunkLoop i_ptr m_ptr n_ptr stk_ptr x_ptr y_ptr z_ptr t_ptr)
      {{ fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ z ∗ stackAfter p b ∗
        stackExtension s b t ∗ F ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ ∃ (out buf : List w64),
        z ↦* out ∗ t ↦* buf ∗ ⌜natValue out = natValue xs * natValue ys⌝) }} := by
  iintro #Hpkg i m n stk x y z t Hp He HF Hz Hx Hy Ht
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  ihave %lz := ownSlice_len $$ Hz
  ihave %lbuf := ownSlice_len $$ Ht
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wz := ownSlice_wf $$ Hz
  ihave %sep := frame.fresh t ts zs ht $$ [$Ht $HF $Hz $Hx $Hy]
  ihave HI : (∃ (j : w64) (r : GoSlice) (out buf : List w64),
      "i" ∷ i_ptr ↦ j ∗ "t" ∷ t_ptr ↦ r ∗ "Hp" ∷ stackAfter p b ∗
      "Hz" ∷ z ↦* out ∗ "Ht" ∷ t ↦* buf ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ r = slice.slice t w64 (W64 0) r.len ∧
        natValue out = natValue (xs.take (sint.nat j)) * natValue ys⌝ : IProp GF)
      $$ [i t Hp Hz Ht]
  · iexists y.len, t, zs, ts
    iframe
    ipureintro
    exact ⟨ly.2, slice_slice_trivial _, by rw [← ly.1]; exact he⟩
  unfold chunkLoop
  wp_for HI
  wp_if_destruct
  rotate_left
  · iframe
    ipureintro
    rw [← List.take_of_length_le (show xs.length ≤ sint.nat j by word)]
    exact Hj.2.2
  wp_apply wp_min_int (j + y.len) x.len
  let k := if sint.Z (j + y.len) < sint.Z x.len then j + y.len else x.len
  have hk : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.len := by
    unfold k; split <;> word
  have hslice : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.cap := by omega
  rw [ite_eq_left hslice]
  wp_auto
  wp_method_call
  wp_auto
  have mid : subslice (sint.nat j) (sint.nat k) xs = (xs.drop (sint.nat j)).take ys.length := by
    rw [subslice, List.take_drop]
    have le : sint.nat k = Min.min (sint.nat j + ys.length) xs.length := by
      unfold k; split <;> word
    rw [le]
    by_cases h : sint.nat j + ys.length ≤ xs.length
    · rw [Nat.min_eq_left h]
    rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
  have llen : (subslice (sint.nat j) (sint.nat k) xs).length ≤ ys.length := by
    rw [mid, List.length_take]; omega
  have cut := ownSlice_slice (GF := GF) j k x dx xs hk
  icases cut.1 $$ Hx with ⟨Hlo, Hmid, Hhi⟩
  ihave %lb := ownSlice_len $$ Ht
  ihave %lo := ownSlice_len $$ Hz
  have fr := (frame.push b t out ht).slice_left j k hk
  wp_apply wp_mul_scratch mul p b _ r t (slice.slice x w64 j k) y buf _ ys dx dy
    Hj.2.1 (apart_slice t x j k (by omega) sep.1) sep.2.1 (by omega) (by omega) fr
    $$ [$Hp $He $HF $Hz $Hlo $Hhi $Ht $Hmid $Hy]
    as %r' ⟨%buf', Hp, ⟨⟨He, HF, Hz⟩, Hlo, Hhi⟩, Ht, Hmid, Hy, %hr⟩
  ihave Hx := cut.2 $$ [$Hlo $Hmid $Hhi]
  rw [mid] at hr
  rw [ite_eq_left (by word)]
  wp_auto
  wp_apply wp_add_product_chunk wp_addTo z t r' xs ys out buf buf' j
    (by word) (by omega) Hj.2.2 hr $$ [$Hz $Ht] as ⟨%out', Hz, Ht, %ho⟩
  wp_for_post
  iframe
  iexists j + y.len, r', out', buf'
  iframe
  ipureintro
  exact ⟨by word, hr.prefix_eq, by rw [show sint.nat (j+y.len) = sint.nat j + ys.length by word]; exact ho⟩

end Perennial.math.big
