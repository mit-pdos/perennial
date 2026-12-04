/-
The proof of `reflect.Zero`.
-/
module

public import Perennial.Spec.reflect.Zero
public import Perennial.Spec.reflect.typeTok
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.reflect.isDirectIface
public import Perennial.Spec.internal.reflectcore.Alloc
public import Perennial.Spec.internal.reflectcore.Load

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

theorem reflect.Zero.wp_proof
    (wp_typeTok : reflect.typeTok.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_isDirectIface : reflect.isDirectIface.spec (GF := GF) (hG := hG))
    (wp_Alloc : internal.reflectcore.Alloc.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG)) :
    reflect.Zero.spec (GF := GF) (hG := hG) := by
  constructor
  · intro V _ _ T u _ _ _ k n hk hd
    wp_start as #Hinit
    try wp_auto
    wp_apply wp_typeTok T
    try wp_auto
    unfold go.tok
    wp_apply wp_TypeKind k null hk
    wp_apply wp_isDirectIface n T null false hd
    wp_apply wp_Alloc (V := V) as %q Hq
    iapply HΦ
    iexact Hq
  · intro V _ _ T u _ _ _ k n hk hd hi hn
    wp_start as #Hinit
    try wp_auto
    wp_apply wp_typeTok T
    try wp_auto
    unfold go.tok
    wp_apply wp_TypeKind k null hk
    wp_apply wp_isDirectIface n T null true hd
    wp_apply wp_Alloc (V := V) as %q Hq
    wp_apply wp_Load.1 (V := V) q (DFrac.own 1) (zero_val V) hi hn $$ [$Hq] as Hq
    iapply HΦ
    itrivial

end proof

end Perennial
