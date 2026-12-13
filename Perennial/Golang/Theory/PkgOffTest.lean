/-
Regression tests for an initializer that knows its own package is not initialized
(`pkgInitOff`, `wp_package_init_self`, `solve_pkg_init_off`; `Perennial/Golang/Theory/Pkg.lean`).

Four hand-written packages, each with an initializer in the shape goose emits (`toyInit` of
`PkgParamTest.lean`): `offleaf` (no imports), `offmid` (imports `offleaf`), `offins` (imports
`offmid`; in a real program, a package whose initializer registers into a registry another
package owns) and `offfrz` (imports `offins` and `offleaf`; the importer that would freeze it).
The tests check that
* `solve_pkg_init_off` proves an import's well-formedness at `pkgInitOff S g` from the one at `g`
  when `S` is outside its closure, and fails when it is not;
* `offins`'s body, after its import's initializer (called at `pkgInitOff [offins] g`, its spec
  unchanged), still knows that `offins` is not initialized: a lower bound passed in has it
  uninitialized (`ownInitializing_off_lb`);
* `offfrz`'s body learns that `offins` is initialized (the `ownGoStateLb` of
  `wp_package_init_self`), and keeps it through a later import;
* the standard `wp_initialize'` forms follow.
-/
module

public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.PkgParamTest

@[expose] public section

namespace Perennial
open Iris Iris.BI Iris.ProofMode

noncomputable section

namespace pkg_id
def offleaf : GoString := go!"example.com/offleaf"
def offmid : GoString := go!"example.com/offmid"
def offins : GoString := go!"example.com/offins"
def offfrz : GoString := go!"example.com/offfrz"
end pkg_id

instance : PkgInfo pkg_id.offleaf where pkgImportedPkgs := []
instance : PkgInfo pkg_id.offmid where pkgImportedPkgs := [pkg_id.offleaf]
instance : PkgInfo pkg_id.offins where pkgImportedPkgs := [pkg_id.offmid]
instance : PkgInfo pkg_id.offfrz where pkgImportedPkgs := [pkg_id.offins, pkg_id.offleaf]

section code
variable [GooseExts] [GoGlobalContext]

def offleaf.initialize' : val := toyInit pkg_id.offleaf []
def offmid.initialize' : val := toyInit pkg_id.offmid [offleaf.initialize']
def offins.initialize' : val := toyInit pkg_id.offins [offmid.initialize']
def offfrz.initialize' : val := toyInit pkg_id.offfrz [offins.initialize', offleaf.initialize']

end code

section instances
variable {hlc : HasLC} {GF : BundledGFunctors}

instance : IsPkgInit (IProp GF) pkg_id.offleaf := define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.offleaf := build_get_is_pkg_init_wf
instance : IsPkgInit (IProp GF) pkg_id.offmid := define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.offmid := build_get_is_pkg_init_wf
instance : IsPkgInit (IProp GF) pkg_id.offins := define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.offins := build_get_is_pkg_init_wf
instance : IsPkgInit (IProp GF) pkg_id.offfrz := define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.offfrz := build_get_is_pkg_init_wf

/-- An import whose closure avoids `S`. -/
example (g : GoString → IProp GF) (h : GetIsPkgInitProp pkg_id.offmid g) :
    GetIsPkgInitProp pkg_id.offmid (pkgInitOff [pkg_id.offins, pkg_id.offfrz] g) := by
  solve_pkg_init_off h

/-- A package reached twice (`offleaf`, directly and through `offmid`'s closure). -/
example (g : GoString → IProp GF) (h : GetIsPkgInitProp pkg_id.offfrz g) :
    GetIsPkgInitProp pkg_id.offfrz (pkgInitOff [pkg_id.toytop] g) := by
  solve_pkg_init_off h

/-- An import whose closure contains a package of `S`: refused. -/
example (g : GoString → IProp GF) (h : GetIsPkgInitProp pkg_id.offmid g) (hf : False) :
    GetIsPkgInitProp pkg_id.offmid (pkgInitOff [pkg_id.offleaf] g) := by
  fail_if_success solve_pkg_init_off h
  exact hf.elim

end instances

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

theorem offleaf.wp_initialize' (g : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.offleaf g) :
    {{ ownInitializing g }} (App (Val offleaf.initialize') (Val #()))
    {{ RET #(); ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.offleaf }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iframe Hown
  is_pkg_init_finish

theorem offmid.wp_initialize' (g : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.offmid g) :
    {{ ownInitializing g }} (App (Val offmid.initialize') (Val #()))
    {{ RET #(); ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.offmid }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply offleaf.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hleaf⟩
  iframe Hown
  is_pkg_init_finish

/-- `offins`'s initializer: its body calls `offmid`'s (unchanged spec) at
`pkgInitOff [offins] g`, and afterwards still has `offins` uninitialized in any lower bound `σ0`
(`Hn`). Its caller learns `offins` is initialized. -/
theorem offins.wp_initialize'_self (g : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.offins g) (σ0 : GMap GoString Bool) :
    {{ ownInitializing g ∗ ownGoStateLb σ0 }} (App (Val offins.initialize') (Val #()))
    {{ RET #(); ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.offins ∗
        ownGoStateLb (GMap.singleton pkg_id.offins true) }} := by
  wp_start as ⟨Hown, #Hlb⟩
  iapply wp_package_init_self (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply offmid.wp_initialize' (pkgInitOff [pkg_id.offins] g)
    (by solve_pkg_init_off Hinit.2.1) $$ Hown as ⟨Hown, #Hmid⟩
  ihave ⟨Hown, %Hn⟩ := ownInitializing_off_lb _ _ σ0 $$ [$Hown $Hlb]
  have _hself : σ0 !! pkg_id.offins ≠ some true := Hn _ (List.mem_singleton_self _)
  ihave Hown := ownInitializing_off_le _ _ $$ Hown
  iframe Hown
  is_pkg_init_finish

/-- The standard form. -/
theorem offins.wp_initialize' (g : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.offins g) :
    {{ ownInitializing g }} (App (Val offins.initialize') (Val #()))
    {{ RET #(); ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.offins }} := by
  iintro %Φ Hown HΦ
  ihave #Hlb0 := ownGoStateLb_empty (GF := GF)
  iapply offins.wp_initialize'_self g Hinit ∅ $$ [$Hown $Hlb0]
  inext
  iintro ⟨Hown, Hins, -⟩
  iapply HΦ
  iframe Hown Hins

/-- `offfrz`'s initializer: after `offins`'s, it knows `offins` is initialized (`Hlb`), still
after `offleaf`'s. -/
theorem offfrz.wp_initialize' (g : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.offfrz g) :
    {{ ownInitializing g }} (App (Val offfrz.initialize') (Val #()))
    {{ RET #(); ownInitializing g ∗ isPkgInit (PROP := IProp GF) pkg_id.offfrz }} := by
  wp_start as Hown
  iapply wp_package_init_self (heq := Hinit.1) $$ [Hown] [HΦ]
  · iframe Hown
    iintro Hown
    wp_auto
    ihave #Hlb0 := ownGoStateLb_empty (GF := GF)
    wp_apply offins.wp_initialize'_self (pkgInitOff [pkg_id.offfrz] g)
      (by solve_pkg_init_off Hinit.2.1) ∅ $$ [$Hown $Hlb0] as ⟨Hown, #Hins, #Hlb⟩
    wp_apply offleaf.wp_initialize' (pkgInitOff [pkg_id.offfrz] g)
      (by solve_pkg_init_off Hinit.2.2.1) $$ Hown as ⟨Hown, #Hleaf⟩
    -- `offins` is initialized (`Hlb`), and stays so through `offleaf`'s initializer
    iclear Hlb
    ihave Hown := ownInitializing_off_le _ _ $$ Hown
    iframe Hown
    is_pkg_init_finish
  · iintro ⟨Hown, Hfrz, -⟩
    iapply HΦ
    iframe Hown Hfrz

end proofs

end

end Perennial
