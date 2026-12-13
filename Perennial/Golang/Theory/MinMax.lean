/-
Specs of the builtin `min` and `max` on the integer types (at two arguments, the only arity
the semantics gives them: `PredeclaredSemantics.min_unfold`, `max_unfold`).

`min(x, y)` at a type `t` whose underlying type is an integer type returns `x` if `x < y` and
`y` otherwise, and `max(x, y)` returns `x` if `y < x` and `y` otherwise, comparing as `t`
does (`sint.Z` for the signed types, `uint.Z` for the unsigned ones): `wp_min_int64`,
`wp_max_uint64`, ... (one pair per integer type), each also at any named type with that
underlying type (`time.Duration`). The value is `x` or `y`, so both specs' results are stated
as an `if`.
-/
module

public import Perennial.Golang.Theory.Auto

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
variable {s : Stuckness} {E : CoPset}

/-- `min(x, y)` at a type whose underlying type is `int`: the smaller of `x` and `y`. -/
theorem wp_min_int {t : go.GoType} [t ↓u go.int] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z x < sint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `int`: the larger of `x` and `y`. -/
theorem wp_max_int {t : go.GoType} [t ↓u go.int] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z y < sint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `int64`: the smaller of `x` and `y`. -/
theorem wp_min_int64 {t : go.GoType} [t ↓u go.int64] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z x < sint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `int64`: the larger of `x` and `y`. -/
theorem wp_max_int64 {t : go.GoType} [t ↓u go.int64] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z y < sint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `int32`: the smaller of `x` and `y`. -/
theorem wp_min_int32 {t : go.GoType} [t ↓u go.int32] (x y : w32) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z x < sint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `int32`: the larger of `x` and `y`. -/
theorem wp_max_int32 {t : go.GoType} [t ↓u go.int32] (x y : w32) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z y < sint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `int16`: the smaller of `x` and `y`. -/
theorem wp_min_int16 {t : go.GoType} [t ↓u go.int16] (x y : w16) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z x < sint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `int16`: the larger of `x` and `y`. -/
theorem wp_max_int16 {t : go.GoType} [t ↓u go.int16] (x y : w16) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z y < sint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `int8`: the smaller of `x` and `y`. -/
theorem wp_min_int8 {t : go.GoType} [t ↓u go.int8] (x y : w8) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z x < sint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `int8`: the larger of `x` and `y`. -/
theorem wp_max_int8 {t : go.GoType} [t ↓u go.int8] (x y : w8) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if sint.Z y < sint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `uint`: the smaller of `x` and `y`. -/
theorem wp_min_uint {t : go.GoType} [t ↓u go.uint] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z x < uint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `uint`: the larger of `x` and `y`. -/
theorem wp_max_uint {t : go.GoType} [t ↓u go.uint] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z y < uint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `uint64`: the smaller of `x` and `y`. -/
theorem wp_min_uint64 {t : go.GoType} [t ↓u go.uint64] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z x < uint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `uint64`: the larger of `x` and `y`. -/
theorem wp_max_uint64 {t : go.GoType} [t ↓u go.uint64] (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z y < uint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `uint32`: the smaller of `x` and `y`. -/
theorem wp_min_uint32 {t : go.GoType} [t ↓u go.uint32] (x y : w32) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z x < uint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `uint32`: the larger of `x` and `y`. -/
theorem wp_max_uint32 {t : go.GoType} [t ↓u go.uint32] (x y : w32) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z y < uint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `uint16`: the smaller of `x` and `y`. -/
theorem wp_min_uint16 {t : go.GoType} [t ↓u go.uint16] (x y : w16) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z x < uint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `uint16`: the larger of `x` and `y`. -/
theorem wp_max_uint16 {t : go.GoType} [t ↓u go.uint16] (x y : w16) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z y < uint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `min(x, y)` at a type whose underlying type is `uint8`: the smaller of `x` and `y`. -/
theorem wp_min_uint8 {t : go.GoType} [t ↓u go.uint8] (x y : w8) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z x < uint.Z y then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

/-- `max(x, y)` at a type whose underlying type is `uint8`: the larger of `x` and `y`. -/
theorem wp_max_uint8 {t : go.GoType} [t ↓u go.uint8] (x y : w8) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) @ s; E
    {{ RET #(if uint.Z y < uint.Z x then x else y); True }} := by
  wp_start
  wp_if_destruct
  all_goals
    split
    all_goals first | (exfalso; omega) | (iapply HΦ; itrivial)

end wps

end Perennial
