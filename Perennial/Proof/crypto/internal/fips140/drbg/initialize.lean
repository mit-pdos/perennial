/-
The proof of `crypto.internal.fips140.drbg.initialize'`: the imports, `drbgPool` (a `sync.Pool` literal), and `init`,
the CTR_DRBG self-test through `fips140.CAST`, which returns at once with FIPS 140-3 mode off.
-/
module

public import Perennial.Spec.crypto.internal.fips140.drbg.initialize
public import Perennial.Spec.bytes.initialize
public import Perennial.Spec.crypto.internal.fips140.initialize
public import Perennial.Spec.crypto.internal.fips140.CAST
public import Perennial.Spec.crypto.internal.sysrand.initialize
public import Perennial.Spec.errors.initialize
public import Perennial.Spec.io.initialize
public import Perennial.Spec.sync.initialize
public import Perennial.Spec.sync.atomic.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.drbg.Assumptions]

/-- A typed points-to of the axiomatized `Counter` that holds of nothing (the generated instance is a
placeholder, `sorry`). It only names the representation of `drbgInstance`'s `atomic.Pointer[Counter]`
(whose values hold no `Counter`: a pointer field and the cell's pointer) for its allocation; no proof
holds a `Counter`. -/
@[instance_reducible]
private def counterNone : TypedPointsto (GF := GF) crypto.internal.fips140.drbg.Counter where
  typedPointstoDef _ _ _ := iprop(False)
  typedPointstoDef_dfractional _ _ :=
    { dfractional _ _ := ⟨false_elim, by iintro ⟨H, -⟩; iexact H⟩
      dfractional_persistent := inferInstance
      dfractional_persist _ := false_elim }
  typedPointstoDef_timeless _ _ _ := inferInstance
  typedPointsto_agree _ _ _ _ _ := by iintro H -; iexfalso; iexact H

/-- The allocation of `drbgInstance` (`var drbgInstance atomic.Pointer[Counter]`). -/
private theorem wp_GlobalAlloc_drbgInstance :
    {{ (True : IProp GF) }}
      (App (Val (go.GlobalAlloc crypto.internal.fips140.drbg.drbgInstance
        (sync.atomic.Pointer.ty crypto.internal.fips140.drbg.Counter.ty))) (Val #()))
    {{ RET #(); True }} := by
  letI : TypedPointsto (GF := GF) crypto.internal.fips140.drbg.Counter := counterNone
  haveI : TypeRepr crypto.internal.fips140.drbg.Counter.ty crypto.internal.fips140.drbg.Counter :=
    go.type_repr_underlying (u := crypto.internal.fips140.drbg.Counter.underlying)
  haveI : IntoValTypedUnderlying (GF := GF) (sync.atomic.Pointer crypto.internal.fips140.drbg.Counter)
      (sync.atomic.Pointer.underlying crypto.internal.fips140.drbg.Counter.ty) := by
    solve_into_val_typed_struct
  wp_start
  wp_apply (wp_GlobalAlloc _ _ (V := sync.atomic.Pointer crypto.internal.fips140.drbg.Counter)) as -
  iapply HΦ
  itrivial

theorem crypto.internal.fips140.drbg.initialize'.wp_proof
    (wp_bytes_initialize : bytes.initialize'.spec (GF := GF) (hG := hG))
    (wp_fips140_initialize : crypto.internal.fips140.initialize'.spec (GF := GF) (hG := hG))
    (wp_errors_initialize : errors.initialize'.spec (GF := GF) (hG := hG))
    (wp_sysrand_initialize : crypto.internal.sysrand.initialize'.spec (GF := GF) (hG := hG))
    (wp_io_initialize : io.initialize'.spec (GF := GF) (hG := hG))
    (wp_sync_initialize : sync.initialize'.spec (GF := GF) (hG := hG))
    (wp_atomic_initialize : sync.atomic.initialize'.spec (GF := GF) (hG := hG))
    (wp_CAST : crypto.internal.fips140.CAST.spec (GF := GF) (hG := hG)) :
    crypto.internal.fips140.drbg.initialize'.spec (GF := GF) (hG := hG) := by
  intro Hoff get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc as HtestingReader
  ipersist HtestingReader
  wp_apply wp_GlobalAlloc as HdrbgPool
  wp_apply wp_GlobalAlloc_drbgInstance
  wp_apply wp_atomic_initialize _ Hinit.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hatomic⟩
  wp_apply wp_sync_initialize _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  wp_apply wp_io_initialize _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hio⟩
  wp_apply wp_sysrand_initialize _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hsysrand⟩
  wp_apply wp_errors_initialize _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Herrors⟩
  wp_apply wp_fips140_initialize Hoff _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hfips140⟩
  wp_apply wp_bytes_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Hbytes⟩
  rw [recv_eq_func_mk BAnon BAnon]
  wp_auto
  -- `init`: `fips140.CAST("CTR_DRBG", func() error {...})`
  wp_func_call
  wp_call
  rw [recv_eq_func_mk BAnon BAnon]
  wp_apply wp_CAST _ _ (by decide)
  iframe Hown
  is_pkg_init_finish

end proof

end Perennial
