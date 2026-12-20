/-
`math/big.nat.montgomery`'s spec.
-/
module
public import Perennial.Proof.math.big.Backing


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

/-- Montgomery multiplication on equally padded inputs. The output has
the same width. It can exceed the modulus until conversion back with y = 1,
when at most one subtraction is needed. -/
abbrev math.big.nat.montgomery.spec : Prop :=
  ∀ (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac) (k n : w64),
    x.len = n → y.len = n → m.len = n → 0 < sint.Z n → 0 < natValue ms →
    (2 : _root_.Int)^64 ∣ natValue ms * uint.Z k + 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms }}
      (App (App (App (App (App (Val (s @!! nat.ty @!! go!"montgomery"))
        (Val #x)) (Val #y)) (Val #m)) (Val #k)) (Val #n))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64,
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing s r ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms ∗
        ⌜r.len = n ∧ natValue ms ∣ radix (sint.nat n) * natValue rs - natValue xs * natValue ys ∧
          (natValue ys = 1 → natValue rs ≤ natValue ms)⌝ }}

end spec

end Perennial
