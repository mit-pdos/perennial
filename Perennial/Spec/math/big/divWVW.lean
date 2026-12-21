/-
`math/big.divWVW`'s spec.
-/
module

public import Perennial.Proof.math.big.Vector

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Divide the vector with extra high word xn by y, allowing in-place division. -/
abbrev math.big.divWVW.spec : Prop :=
  ∀ (z x : GoSlice) (zs xs : List w64) (dx : DFrac) (xn y : w64),
    x.len = z.len → (x.ptr = z.ptr → xs = zs) → uint.Z xn < uint.Z y →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ otherWords z x xs dx }}
      (App (App (App (App (Val (@! divWVW)) (Val #z)) (Val #xn)) (Val #x)) (Val #y))
    {{ (r : w64), RET #r; ∃ qs : List w64,
        z ↦* qs ∗ otherWords z x xs dx ∗
        ⌜natValue xs + radix xs.length * uint.Z xn = natValue qs * uint.Z y + uint.Z r ∧
          uint.Z r < uint.Z y⌝ }}

end spec

end Perennial
