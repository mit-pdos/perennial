/-
`wp_pures` on a run of `let:`s looked up by position (`goose.wp.letRunIndexed`,
`envRun_lookup` in `Golang/Theory/SubstEnv.lean`): regression tests at a lowered threshold.

- `t_indexed`: twelve `let:`s named `$v0`, ..., `$v11` (the threshold exactly the run's length;
  past `$v9`, `$v10`: the names are ordered shorter first), a body using variables of the run,
  a variable the run does not bind (`y`), and one bound by a function inside the body (`z`);
  the proof must look up the run's variables by position (it uses `envRun_lookup`).
- `t_shadow`: a run rebinding `$v1` is not indexed (its names are not increasing) and is
  stepped binding by binding; the later binding wins.
-/
module

public import Perennial.Golang.Theory

@[expose] public section

namespace Perennial
namespace LetRunIndexedTest

open Iris Iris.BI

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

set_option goose.wp.letRunIndexed 12 in
theorem t_indexed (Φ : val → IProp GF) :
    Φ (PairV #(W64 0) (PairV #(W64 10)
        (RecV BAnon (BNamed "z") (Pair (Var "z") (Pair (Val #(W64 3)) (Var "y")))))) ⊢
    WP (App (Rec BAnon (BNamed "$v0") (
        App (Rec BAnon (BNamed "$v1") (
        App (Rec BAnon (BNamed "$v2") (
        App (Rec BAnon (BNamed "$v3") (
        App (Rec BAnon (BNamed "$v4") (
        App (Rec BAnon (BNamed "$v5") (
        App (Rec BAnon (BNamed "$v6") (
        App (Rec BAnon (BNamed "$v7") (
        App (Rec BAnon (BNamed "$v8") (
        App (Rec BAnon (BNamed "$v9") (
        App (Rec BAnon (BNamed "$v10") (
        App (Rec BAnon (BNamed "$v11") (
          Pair (Var "$v0") (Pair (Var "$v10")
            (Rec BAnon (BNamed "z") (Pair (Var "z") (Pair (Var "$v3") (Var "y")))))
        )) (Val #(W64 11))
        )) (Val #(W64 10))
        )) (Val #(W64 9))
        )) (Val #(W64 8))
        )) (Val #(W64 7))
        )) (Val #(W64 6))
        )) (Val #(W64 5))
        )) (Val #(W64 4))
        )) (Val #(W64 3))
        )) (Val #(W64 2))
        )) (Val #(W64 1))
        )) (Val #(W64 0))) {{ Φ }} := by
  iintro HΦ
  wp_pures
  iexact HΦ

-- the indexed lookup ran: the proof uses `envRun_lookup`
run_meta do
  let some v := (← Lean.withoutExporting (Lean.getConstInfo ``t_indexed)).value? (allowOpaque := true) | throwError "no proof"
  unless v.getUsedConstants.contains ``envRun_lookup do
    throwError "t_indexed: the run was not looked up by position"

set_option goose.wp.letRunIndexed 2 in
theorem t_shadow (Φ : val → IProp GF) :
    Φ (PairV #(W64 0) #(W64 2)) ⊢
    WP (App (Rec BAnon (BNamed "$v0") (
        App (Rec BAnon (BNamed "$v1") (
        App (Rec BAnon (BNamed "$v1") (
          Pair (Var "$v0") (Var "$v1")
        )) (Val #(W64 2))
        )) (Val #(W64 1))
        )) (Val #(W64 0))) {{ Φ }} := by
  iintro HΦ
  wp_pures
  iexact HΦ

run_meta do
  let some v := (← Lean.withoutExporting (Lean.getConstInfo ``t_shadow)).value? (allowOpaque := true) | throwError "no proof"
  if v.getUsedConstants.contains ``envRun_lookup then
    throwError "t_shadow: a run with a rebound name was looked up by position"

end

/-- info: 'Perennial.LetRunIndexedTest.t_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_indexed

end LetRunIndexedTest
end Perennial
