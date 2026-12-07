/-
The proof of `time.Since`.
-/
module

public import Perennial.Spec.time.Since
public import Perennial.Spec.time.runtimeIsBubbled
public import Perennial.Spec.time.runtimeNano
public import Perennial.Spec.time.subMono
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Time__Sub
public import Perennial.Proof.time.PtrMethods

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.Since.wp_proof
    (wp_runtimeIsBubbled : time.runtimeIsBubbled.spec (GF := GF) (hG := hG))
    (wp_runtimeNano : time.runtimeNano.spec (GF := GF) (hG := hG))
    (wp_subMono : time.subMono.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Time_Sub : time.Time.Sub.spec (GF := GF) (hG := hG)) :
    time.Since.spec (GF := GF) (hG := hG) := by
  intro r t
  wp_start as #Hclk
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨⟨%sn, #Hsn⟩, ⟨%loc, #Hloc⟩, -⟩
  wp_auto
  repeat' (first | wp_if_destruct |
    wp_apply wp_runtimeIsBubbled |
    wp_apply (wp_runtimeNano _) $$ [$Hclk] as %x ⟨%Hx, ⟨%mono, #Hlb, %Hmono⟩⟩ |
    wp_apply wp_subMono as %d %Hd |
    wp_apply (wp_Now _) $$ [$Hclk] as %now ⟨%sec, %mono, %s, #Hlb, %Hmono, #Hs, %-, %-⟩ |
    wp_apply wp_Time_Sub as %d - |
    wp_apply Time.wp_ptr_Sub_of wp_Time_Sub $$ [$t] as %d t)
  all_goals wp_end
  · iexists mono, s
    iframe Hlb Hs
    ipureintro
    refine ⟨Hmono, fun h => ?_⟩
    exact absurd Hif (of_decide_eq_true h)
  · iexists mono, sn
    iframe Hlb Hsn
    ipureintro
    exact ⟨Hmono.1, fun _ => by rw [← Hmono.2]; exact Hd⟩

end proof

end Perennial
