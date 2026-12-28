/-
The proof of `reflect.implements`.
-/
module

public import Perennial.Spec.reflect.implements
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.internal.reflectcore.Alloc
public import Perennial.Spec.internal.reflectcore.Load
public import Perennial.Spec.internal.reflectcore.AssertOk
public import Perennial.Proof.internal.reflectlite.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem reflect.implements.wp_proof
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_Alloc : internal.reflectcore.Alloc.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_AssertOk : internal.reflectcore.AssertOk.spec (GF := GF) (hG := hG)) :
    reflect.implements.spec (GF := GF) (hG := hG) := by
  constructor
  · intro T uT _ _ kT v hkT h20
    wp_start as #Hinit
    wp_auto
    unfold go.tok
    wp_apply wp_TypeKind kT null hkT
    simp only [decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 20 from internal.reflectlite.kind_ne64 kT 20 (internal.reflectlite.kindOf_lt hkT) (by omega) h20)]
    try wp_auto
    iapply HΦ
    itrivial
  · intro T elems _ _ W _ _ V uV _ _ _ kV hkV hi hn
    wp_start as #Hinit
    wp_auto
    unfold go.tok
    wp_apply wp_TypeKind 20 null internal.reflectlite.kindOf_interface
    try wp_auto
    wp_apply wp_TypeKind kV null hkV
    simp only [decide_eq_false (show (W64 (kV : Int) : w64) ≠ W64 20 from internal.reflectlite.kind_ne64 kV 20 (internal.reflectlite.kindOf_lt hkV) (by omega) (internal.reflectlite.kindOf_ne_20 hkV hi))]
    try wp_auto
    wp_apply wp_Alloc (V := W) (T := V) #null as %q Hq
    wp_apply wp_Load.1 q (DFrac.own 1) (zero_val W) hi hn $$ [$Hq] as Hq
    wp_apply wp_AssertOk (T := T) null (interface.mkOk V #(zero_val W))
    iapply HΦ
    itrivial

end proof

end Perennial
