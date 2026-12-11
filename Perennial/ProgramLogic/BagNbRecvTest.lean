/-
Usage of the bag channel's non-blocking receive (`Chan/Idioms/Bag.lean`): the atomic updates a
`select { case v := <-ch: ...; default: ... }` on a bag needs, in both of the channel model's
forms (`nonblockingRecvAu`'s conjunction and `nonblockingRecvAuAlt`), for a bag of locations
whose values carry a resource `P`.
-/
module

public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section

namespace Perennial
namespace BagNbRecvTest

open Iris Iris.BI

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The `select`'s receive case with a `default` (`nonblockingRecvAu`): a received location
comes with `P`, else the `default` branch's `Pnr`. -/
theorem bag_select_default (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF)
    (Φ : Loc → Bool → IProp GF) (Pnr : IProp GF) :
    ⊢ isChanBag γ ch P -∗ ((∀ v, P v -∗ Φ v true) ∧ Pnr) -∗ nonblockingRecvAu γ Loc Φ Pnr := by
  iintro #Hb HΦ
  unfold nonblockingRecvAu
  isplit
  · icases HΦ with ⟨HΦ, -⟩
    iapply bag_nb_recv_au_now $$ Hb HΦ
  · icases HΦ with ⟨-, Hnr⟩
    iexact Hnr

/-- The same in the `Alt` form, paying a later credit. -/
theorem bag_select_default_alt (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF)
    (Φ : Loc → Bool → IProp GF) (Pnr : IProp GF) :
    ⊢ £ 1 -∗ isChanBag γ ch P -∗ ((∀ v, P v -∗ Φ v true) ∧ Pnr) -∗
      nonblockingRecvAuAlt γ Loc Φ Pnr := by
  iintro Hlc #Hb HΦ
  iapply bag_nb_recv_au_alt $$ Hlc Hb
  isplit
  · icases HΦ with ⟨HΦ, -⟩
    inext
    iexact HΦ
  · icases HΦ with ⟨-, Hnr⟩
    iexact Hnr

/-- info: 'Perennial.BagNbRecvTest.bag_select_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bag_select_default
/-- info: 'Perennial.BagNbRecvTest.bag_select_default_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bag_select_default_alt
/-- info: 'Perennial.bag_nb_recv_au' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bag_nb_recv_au

end

end BagNbRecvTest
end Perennial
