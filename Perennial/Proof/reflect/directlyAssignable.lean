/-
The proof of `reflect.directlyAssignable`.
-/
module

public import Perennial.Spec.reflect.directlyAssignable
public import Perennial.Spec.reflect.tokIdent
public import Perennial.Spec.reflect.isDefined
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.internal.reflectcore.TypeUnderlying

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

theorem reflect.directlyAssignable.wp_proof
    (wp_tokIdent : reflect.tokIdent.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_isDefined : reflect.isDefined.spec (GF := GF) (hG := hG)) :
    reflect.directlyAssignable.spec (GF := GF) (hG := hG) := by
  constructor
  · intro T hid
    wp_start as #Hinit
    try wp_auto
    wp_apply wp_tokIdent T hid
    try wp_auto
    iapply HΦ
    itrivial
  · intro T V uT uV _ _ _ _ kT kV hkT hkV hTV hne
    have hUT : underlying T = uT := go.is_underlying
    have hUV : underlying V = uV := go.is_underlying
    have hlt := internal.reflectlite.kindOf_lt hkT
    wp_start as #Hinit
    try wp_auto
    have hneq : go.PointerType T ≠ go.PointerType V := by simpa using hTV
    try unfold go.tok
    try wp_auto
    try rw [ite_eq_right hneq]
    try wp_auto
    wp_apply wp_TypeKind kT null hkT
    try wp_auto
    rw [show (interface.mkOk (go.PointerType T) #null : GoInterface) = go.tok T from rfl]
    wp_apply wp_isDefined (T := T) kT hkT
    cases hdT : internal.reflectlite.isDefinedT T
    · try wp_auto
      try unfold go.tok
      wp_apply wp_TypeKind kV null hkV
      by_cases hk : kT = kV
      · subst hk
        obtain ⟨huu, h18, h19, h20, h25⟩ : uT ≠ uV ∧ kT ≠ 18 ∧ kT ≠ 19 ∧ kT ≠ 20 ∧ kT ≠ 25 := by
          rcases hne with h | h | h
          · simp [hdT] at h
          · exact absurd rfl h
          · exact h
        try simp only [_root_.decide_true, Bool.not_true]
        try wp_auto
        iterate 4 ((try simp only [decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 25 from internal.reflectlite.kind_ne64 kT 25 hlt (by omega) h25), decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 20 from internal.reflectlite.kind_ne64 kT 20 hlt (by omega) h20), decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 19 from internal.reflectlite.kind_ne64 kT 19 hlt (by omega) h19), decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 18 from internal.reflectlite.kind_ne64 kT 18 hlt (by omega) h18), Bool.false_eq_true, ↓reduceIte]); (try wp_auto))
        wp_apply wp_TypeUnderlying T null
        wp_apply wp_TypeUnderlying V null
        rw [hUT, hUV]
        try unfold go.tok
        have hneq : go.PointerType uT ≠ go.PointerType uV := by simpa using huu
        try rw [ite_eq_right hneq]
        try wp_auto
        iapply HΦ
        itrivial
      · simp only [decide_eq_false (internal.reflectlite.kind_ne64 kT kV hlt (internal.reflectlite.kindOf_lt hkV) hk)]
        try wp_auto
        iapply HΦ
        itrivial
    · try wp_auto
      rw [show (interface.mkOk (go.PointerType V) #null : GoInterface) = go.tok V from rfl]
      wp_apply wp_isDefined (T := V) kV hkV
      cases hdV : internal.reflectlite.isDefinedT V
      · try wp_auto
        try unfold go.tok
        wp_apply wp_TypeKind kV null hkV
        by_cases hk : kT = kV
        · subst hk
          obtain ⟨huu, h18, h19, h20, h25⟩ : uT ≠ uV ∧ kT ≠ 18 ∧ kT ≠ 19 ∧ kT ≠ 20 ∧ kT ≠ 25 := by
            rcases hne with h | h | h
            · simp [hdT, hdV] at h
            · exact absurd rfl h
            · exact h
          try simp only [_root_.decide_true, Bool.not_true]
          try wp_auto
          iterate 4 ((try simp only [decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 25 from internal.reflectlite.kind_ne64 kT 25 hlt (by omega) h25), decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 20 from internal.reflectlite.kind_ne64 kT 20 hlt (by omega) h20), decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 19 from internal.reflectlite.kind_ne64 kT 19 hlt (by omega) h19), decide_eq_false (show (W64 (kT : Int) : w64) ≠ W64 18 from internal.reflectlite.kind_ne64 kT 18 hlt (by omega) h18), Bool.false_eq_true, ↓reduceIte]); (try wp_auto))
          wp_apply wp_TypeUnderlying T null
          wp_apply wp_TypeUnderlying V null
          rw [hUT, hUV]
          try unfold go.tok
          have hneq : go.PointerType uT ≠ go.PointerType uV := by simpa using huu
          try rw [ite_eq_right hneq]
          try wp_auto
          iapply HΦ
          itrivial
        · simp only [decide_eq_false (internal.reflectlite.kind_ne64 kT kV hlt (internal.reflectlite.kindOf_lt hkV) hk)]
          try wp_auto
          iapply HΦ
          itrivial
      · try wp_auto
        iapply HΦ
        itrivial

end proof

end Perennial
