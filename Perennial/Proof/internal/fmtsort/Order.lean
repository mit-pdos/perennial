/-
What it means for `compare` to order the keys of a type (`comparesKeys`).
-/
module

public import Perennial.Proof.internal.fmtsort.Base
public import Perennial.Proof.reflect.Holds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.fmtsort

section order
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

/-- `compare(a, b)` orders the `Value`s that hold keys of type `T` by the order `lt` of the keys:
negative if `a`'s key is less than `b`'s, positive if `b`'s is less than `a`'s, else 0. It only
reads what they hold. -/
def comparesKeys (T : go.GoType) {K : Type} [ZeroVal K] [TypedPointsto (GF := GF) K]
    (lt : K → K → Prop) : Prop :=
  ∀ (a b : reflect.Value) (dqa dqb : DFrac) (x y : K),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.fmtsort ∗ a.holds T dqa x ∗ b.holds T dqb y }}
      (App (App (Val (@! compare)) (Val #a)) (Val #b))
    {{ (r : w64), RET #r; a.holds T dqa x ∗ b.holds T dqb y ∗
        ⌜(sint.Z r < 0 ↔ lt x y) ∧ (0 < sint.Z r ↔ lt y x)⌝ }}

end order

end internal.fmtsort

end Perennial
