/- Compact a multiword mantissa before rounding to 53 bits. -/
module

public import Perennial.Proof.math.big.IntegerMantissa

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Move the last word into position zero, keeping ownership of the entire slice. -/
theorem wp_moveTop (s : GoSlice) (ws : List w64) (k : w64)
    (hk : k.toNat+1 = ws.length) (small : ws.length < 2^63) :
    {{ (s ↦* ws : IProp GF) }}
      (App (App (Val #(functions go.copy [nat.ty])) (Val #s))
        (Val #(slice.slice s w64 k s.len)))
    {{ (n : w64), RET #n; s ↦* (wordAt ws (ws.length-1) :: ws.drop 1) }} := by
  iintro %Φ Hs HΦ
  ihave %len := ownSlice_len $$ Hs
  have cp := wp_slice_copy_within (s := .NotStuck) (E := ⊤) (st := nat.ty) (t := Word.ty)
    (GF := GF) s ws (W64 0) s.len k s.len
    ⟨by decide,by word,by omega⟩ ⟨by word,by word,by omega⟩
  rw [← slice_slice_trivial (V := w64)] at cp
  wp_apply cp $$ Hs as %nr ⟨-,Hs⟩
  have ix : ws.length-1 < ws.length := by omega
  have last : ws.drop (ws.length-1) = [wordAt ws (ws.length-1)] := by
    rw [List.drop_eq_getElem_cons ix,Nat.sub_add_cancel (by omega),List.drop_length,wordAt_eq _ _ ix]
  simp only [subslice,← len.1,
    show sint.nat k = ws.length-1 by word,Nat.sub_zero,List.take_zero,List.drop_zero,
    List.take_length,List.drop_length,List.nil_append,List.append_nil,last,
    show ws.length-(ws.length-1) = 1 by omega,List.take_of_length_le
      (show [wordAt ws (ws.length-1)].length ≤ ws.length by simp; omega)]
  iapply HΦ; iframe


end Perennial.math.big
