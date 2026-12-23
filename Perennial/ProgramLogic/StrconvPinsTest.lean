/-
The translated strconv.AppendBool, AppendInt and AppendUint call internal/strconv's functions of the
same names. Both bodies must be fixed by strconv.Assumptions.

A client of strconv.AppendFloat: appending a zero, NaN, the infinities, a denormal and ordinary
numbers to a nil slice returns.
-/
module

import Perennial.Code.strconv
import Perennial.Proof.strconv.Link

namespace Perennial

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
variable [strconv.Assumptions]

example : ∃ body, FuncUnfold strconv.AppendBool [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendBool [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strconv.AppendInt [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendInt [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strconv.AppendUint [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendUint [] body := ⟨_, inferInstance⟩


example : ∃ body, FuncUnfold strconv.AppendFloat [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendFloat [] body := ⟨_, inferInstance⟩

end

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strconv.Assumptions]

/-- `strconv.AppendFloat(nil, x, 'f', -1, 64)` returns a slice of some bytes. -/
theorem StrconvPinsTest.appendFloat_nil (x : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv }}
      (App (App (App (App (App (Val #(functions strconv.AppendFloat [])) (Val #slice.nil)) (Val #x))
        (Val #(W8 102))) (Val #(W64 (-1)))) (Val #(W64 64)))
    {{ (d : GoSlice), RET #d; ∃ q : List w8, d ↦* q }} := by
  wp_start_folded as #Hpkg
  wp_apply strconv.wp_AppendFloat slice.nil [] x $$ [] as %d ⟨%q, Hd, -, -⟩
  · isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  rw [List.nil_append]
  iapply HΦ
  iexists q
  iexact Hd

/-- The values, by their bits: `0`, `-0`, NaN, `+Inf`, `-Inf`, the least denormal, the greatest one,
`1` (whose mantissa is `2^52`), `0.1`, `-2.5` and the greatest finite `float64`. -/
def StrconvPinsTest.floats : List w64 :=
  [W64 0, W64 0x8000000000000000, W64 0x7FF8000000000001, W64 0x7FF0000000000000,
    W64 0xFFF0000000000000, W64 1, W64 0x000FFFFFFFFFFFFF, W64 0x3FF0000000000000,
    W64 0x3FB999999999999A, W64 0xC004000000000000, W64 0x7FEFFFFFFFFFFFFF]

example : ∀ x ∈ StrconvPinsTest.floats,
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv }}
      (App (App (App (App (App (Val #(functions strconv.AppendFloat [])) (Val #slice.nil)) (Val #x))
        (Val #(W8 102))) (Val #(W64 (-1)))) (Val #(W64 64)))
    {{ (d : GoSlice), RET #d; ∃ q : List w8, d ↦* q }} :=
  fun x _ => StrconvPinsTest.appendFloat_nil x

end

end Perennial
