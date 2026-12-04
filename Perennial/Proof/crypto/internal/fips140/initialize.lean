/-
The proof of `crypto.internal.fips140.initialize'`: `init` reads the `fips140` setting
(`fips140deps/godebug.Value`) and, for `""` or `"off"`, leaves `Enabled` `false`.
-/
module

public import Perennial.Spec.crypto.internal.fips140.initialize
public import Perennial.Spec.strings.initialize
public import Perennial.Spec.crypto.internal.fips140deps.godebug.initialize
public import Perennial.Spec.crypto.internal.fips140deps.godebug.Value

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.Assumptions]

theorem crypto.internal.fips140.initialize'.wp_proof
    (wp_strings_initialize : strings.initialize'.spec (GF := GF) (hG := hG))
    (wp_godebug_initialize : crypto.internal.fips140deps.godebug.initialize'.spec (GF := GF) (hG := hG))
    (wp_Value : crypto.internal.fips140deps.godebug.Value.spec (GF := GF) (hG := hG)) :
    crypto.internal.fips140.initialize'.spec (GF := GF) (hG := hG) := by
  intro Hoff get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc as Hdebug
  wp_apply wp_GlobalAlloc as HEnabled
  ipersist HEnabled
  wp_apply wp_strings_initialize _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hstrings⟩
  wp_apply wp_godebug_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Hgodebug⟩
  wp_func_call
  wp_call
  wp_apply wp_Value as %v %Hv
  have Hv' : v = go!"" ∨ v = go!"off" := by
    rcases Hv with rfl | rfl
    · exact Hoff
    · exact Or.inl rfl
  rcases Hv' with rfl | rfl
  all_goals
    wp_auto
    iframe Hown
    is_pkg_init_finish

end proof

end Perennial
