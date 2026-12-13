/-
`wp_apply` never closes a goal with a silent `sorry` (regression tests, etcd-grove#93).

Before mit-pdos/perennial#680, `wp_apply` could fail in a step on one of its goals, admit
the goal through `<;>`'s error recovery and abort, so that the proof elaborated with a
`sorry` and the error was not shown. Downstream proofs met it in several shapes; each
theorem below is one of them, reduced. Each must elaborate without `sorryAx` (the
`#guard_msgs` on `#print axioms` fail loudly otherwise). `t_deferred` is the shape of
etcd-grove's `RunLeaseExpiry` (a deferred call's wand at a postcondition `Ψ` introduced in
the proof): with #680's tactic changes reverted it elaborates with `sorryAx` and no error
at the `wp_apply`.

The last test checks that a `wp_apply` (and `wp_apply_core`) that cannot apply its spec is
an error at the tactic, not an admitted goal.
-/
module

public import Perennial.Golang.Theory
public import Perennial.ProgramLogic.AtomicFupd

@[expose] public section

namespace Perennial
namespace WpApplyNoSorryTest

open Iris Iris.BI

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- A spec whose postcondition binds nothing, its premise framed (`$$ [$HP]`); the
continuation (the call of `g`) must survive. -/
theorem t_noBinderPost (f g : val) (P Q : IProp GF) :
    ⊢ (□ {{ P }} (App (Val f) (Val #())) {{ RET #(); Q }}) -∗
      (□ {{ Q }} (App (Val g) (Val #())) {{ RET #(); True }}) -∗
      P -∗
      WP (Seq (App (Val f) (Val #())) (App (Val g) (Val #()))) {{ _v, True }} := by
  iintro #Hf #Hg HP
  wp_apply Hf $$ [$HP] as HQ
  wp_apply Hg $$ [$HQ]
  itrivial

/-- An Iris hypothesis applied with a Lean argument (`%b`) of a variable that a
`cases` replaced after an earlier `wp_apply ... as %b`. -/
theorem t_afterCases (f g : val) :
    ⊢ (□ ({{ True }} (App (Val f) (Val #())) {{ (b : Bool), RET #b; True }} : IProp GF)) -∗
      (□ ∀ b : Bool, {{ True }} (App (Val g) (Val #b)) {{ RET #(); True }}) -∗
      WP (App (Val g) (App (Val f) (Val #()))) {{ _v, True }} := by
  iintro #Hf #Hg
  wp_apply Hf as %b _
  cases b
  · wp_apply Hg $$ %false
    itrivial
  · wp_apply Hg $$ %true
    itrivial

/-- A Lean spec (a `have`) whose instance names a variable introduced by an earlier
`wp_apply ... as %n`. -/
theorem t_haveLocal (f g : val)
    (hg : ∀ (n : Nat), ⊢ ({{ True }} (App (Val g) (Val #())) {{ RET #(); ⌜n = n⌝ }} : IProp GF)) :
    ⊢ (□ ({{ True }} (App (Val f) (Val #())) {{ (_n : Nat), RET #(); True }} : IProp GF)) -∗
      WP (Seq (App (Val f) (Val #())) (App (Val g) (Val #()))) {{ _v, True }} := by
  iintro #Hf
  wp_apply Hf as %n _
  have hgn := hg n
  wp_apply hgn as %_
  itrivial

/-- A logically atomic spec applied with `wp_bind; iapply`, then `wp_apply` in the
continuation after the atomic update is closed. -/
theorem t_afterAtomic (f g : val) (P Q : IProp GF) :
    ⊢ (<<{ P }>> (App (Val f) (Val #())) @@ ∅ <<{ Q }>> {{ RET #(); True }}) -∗
      (□ {{ Q }} (App (Val g) (Val #())) {{ RET #(); True }}) -∗
      P -∗
      WP (Seq (App (Val f) (Val #())) (App (Val g) (Val #()))) {{ _v, True }} := by
  iintro #Hf #Hg HP
  wp_bind (App (Val f) (Val #()))
  iapply Hf
  inext
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iframe
  iintro HQ
  imod Hmask with _
  imodintro
  iintro -
  wp_pures
  wp_apply Hg $$ [$HQ]
  itrivial

/-- `wp_apply` of the logically atomic spec itself: the goal is its atomic update. -/
theorem t_atomic (f g : val) (P Q : IProp GF) :
    ⊢ (<<{ P }>> (App (Val f) (Val #())) @@ ∅ <<{ Q }>> {{ RET #(); True }}) -∗
      (□ {{ Q }} (App (Val g) (Val #())) {{ RET #(); True }}) -∗
      P -∗
      WP (Seq (App (Val f) (Val #())) (App (Val g) (Val #()))) {{ _v, True }} := by
  iintro #Hf #Hg HP
  wp_apply Hf
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iframe
  iintro HQ
  imod Hmask with _
  imodintro
  iintro -
  wp_auto
  wp_apply Hg $$ [$HQ]
  itrivial

/-- A deferred call's wand `∀ Ψ, ▷ Ψ #() -∗ WP e {{ Ψ }}` applied at a postcondition `Ψ`
introduced in the proof (etcd-grove's `RunLeaseExpiry`). -/
theorem t_deferred (dv : val) :
    ⊢ (□ ∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val dv) (Val #())) {{ Ψ }}) -∗
      □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val dv) (Val #())) {{ Ψ }}) := by
  iintro #Hdv !> %Ψ HΨ
  wp_apply Hdv
  iexact HΨ

/-- A frame list that leaves a premise goal, proved in a bullet before the
continuation. -/
theorem t_frameBullet (f g : val) (P R R' Q : IProp GF) :
    ⊢ (□ {{ P ∗ R }} (App (Val f) (Val #())) {{ RET #(); Q }}) -∗
      (□ {{ Q }} (App (Val g) (Val #())) {{ RET #(); True }}) -∗
      (R' -∗ R) -∗ P -∗ R' -∗
      WP (Seq (App (Val f) (Val #())) (App (Val g) (Val #()))) {{ _v, True }} := by
  iintro #Hf #Hg Hw HP HR
  wp_apply Hf $$ [$HP Hw HR] as HQ
  · iapply Hw
    iexact HR
  wp_apply Hg $$ [$HQ]
  itrivial

/-- A spec that applies nowhere is an error at `wp_apply` and at `wp_apply_core`
(`fail_if_success`), not an admitted goal. -/
theorem t_noMatchFails (f g : val) :
    ⊢ (□ ({{ True }} (App (Val g) (Val #())) {{ RET #(); True }} : IProp GF)) -∗
      (□ ({{ True }} (App (Val f) (Val #())) {{ RET #(); True }} : IProp GF)) -∗
      WP (App (Val f) (Val #())) {{ _v, True }} := by
  iintro #Hg #Hf
  fail_if_success wp_apply Hg
  fail_if_success wp_apply_core Hg
  wp_apply Hf
  itrivial

/-- info: 'Perennial.WpApplyNoSorryTest.t_noBinderPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_noBinderPost
/-- info: 'Perennial.WpApplyNoSorryTest.t_afterCases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_afterCases
/-- info: 'Perennial.WpApplyNoSorryTest.t_haveLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_haveLocal
/-- info: 'Perennial.WpApplyNoSorryTest.t_afterAtomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_afterAtomic
/-- info: 'Perennial.WpApplyNoSorryTest.t_atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_atomic
/-- info: 'Perennial.WpApplyNoSorryTest.t_deferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_deferred
/-- info: 'Perennial.WpApplyNoSorryTest.t_frameBullet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_frameBullet
/-- info: 'Perennial.WpApplyNoSorryTest.t_noMatchFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t_noMatchFails

end

end WpApplyNoSorryTest
end Perennial
