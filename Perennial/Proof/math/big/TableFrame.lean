/- The live stack segments behind a table of mutable magnitudes. -/
module

public import Perennial.Proof.math.big.StackProduct
public import Perennial.Proof.math.big.PowerTable

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def storage (ts : List GoSlice) : IProp GF :=
  iprop([∗list] t ∈ ts, ∃ ws : List w64, t ↦* ws)

def preciseStorage (ts : List GoSlice) (f : Nat → List w64) : IProp GF :=
  iprop([∗list] i ↦ t ∈ ts, t ↦* f i)

structure TableFrame (s b : GoSlice) (base : List w64) (A : IProp GF) (ts : List GoSlice) : Prop where
  cover : ∀ f, covers b (iprop(A ∗ preciseStorage ts f))
  release : (A ∗ storage ts : IProp GF) ⊢ stackRelease s b ∗ s ↦* base

theorem TableFrame.start (s b t : GoSlice) (base : List w64) :
    TableFrame s b base (iprop(stackExtension s b t ∗ s ↦* base) : IProp GF) [t] := by
  constructor
  · have hs : covers s (iprop(s ↦* base) : IProp GF) := by
      unfold covers; iintro H; iexists base; iframe; iintro H; iframe
    intro f
    unfold covers preciseStorage
    iintro ⟨⟨He, Hs⟩, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ht, -⟩
    have h := covers_extension s b t _ (f 0) hs
    unfold covers at h
    icases h $$ [$He $Hs $Ht] with ⟨%vs, Hb, Hclose⟩
    iexists vs; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨He, Hs, Ht⟩
    iframe He Hs
    iapply BigSepL.bigSepL_cons.2
    iframe Ht
    iapply BigSepL.bigSepL_nil.2; iempintro
  unfold storage
  iintro ⟨⟨He, Hs⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%ws, Ht⟩, -⟩
  iframe Hs
  iapply release_extension s b t ws $$ [$He $Ht]

theorem TableFrame.push {s b : GoSlice} {base : List w64} {A : IProp GF} {ts : List GoSlice}
    (frame : TableFrame s b base A ts) (c t : GoSlice) :
    TableFrame s c base (iprop(stackExtension b c t ∗ A)) (ts ++ [t]) := by
  constructor
  · intro f
    unfold covers preciseStorage
    iintro ⟨⟨He, HA⟩, H⟩
    icases BigSepL.bigSepL_snoc.1 $$ H with ⟨H, Ht⟩
    have h := covers_extension b c t _ (f ts.length) (frame.cover f)
    unfold covers preciseStorage at h
    icases h $$ [$He $HA $H $Ht] with ⟨%vs, Hc, Hclose⟩
    iexists vs; iframe Hc
    iintro Hc
    icases Hclose $$ Hc with ⟨He, ⟨HA, H⟩, Ht⟩
    iframe He HA
    iapply BigSepL.bigSepL_snoc.2
    iframe
  unfold storage
  iintro ⟨⟨He, HA⟩, H⟩
  icases BigSepL.bigSepL_snoc.1 $$ H with ⟨H, %ws, Ht⟩
  have rel := frame.release
  unfold storage at rel
  icases rel $$ [$HA $H] with ⟨Hab, Hs⟩
  ihave Hbc := release_extension b c t ws $$ [$He $Ht]
  iframe Hs
  iapply stackRelease.trans s b c $$ [$Hab $Hbc]



/-- The stack can borrow a collection of slices from P and return their
exact contents, even if P has hidden the individual word lists. -/
def lendsBuffers (P : IProp GF) (ts : List GoSlice) : Prop :=
  ∀ (b : GoSlice) (G : IProp GF),
    (∀ f, covers b (iprop(G ∗ preciseStorage ts f))) → covers b (iprop(G ∗ P))

theorem lendsBuffers.single {P : IProp GF} {t : GoSlice} (h : covers t P) :
    lendsBuffers P [t] := by
  intro b G hc
  unfold covers preciseStorage at *
  iintro ⟨HG, HP⟩
  icases h $$ HP with ⟨%ws, Ht, Hret⟩
  icases hc (fun _ => ws) $$ [HG Ht] with ⟨%vs, Hb, Hclose⟩
  · iframe HG; iapply BigSepL.bigSepL_cons.2; iframe Ht
    iapply BigSepL.bigSepL_nil.2; iempintro
  iexists vs; iframe Hb
  iintro Hb
  icases Hclose $$ Hb with ⟨HG, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ht, -⟩
  iframe HG
  iapply Hret; iframe

theorem preciseStorage_append (ts us : List GoSlice) (f g : Nat → List w64) :
    preciseStorage (GF := GF) (ts ++ us) (fun i => if i < ts.length then f i else g (i-ts.length)) =
      iprop(preciseStorage ts f ∗ preciseStorage us g) := by
  unfold preciseStorage
  rw [BigSepL.bigSepL_append.to_eq]
  congr 1
  · apply BigSepL.bigSepL_eq
    intro i t h
    simp only [ite_eq_left (List.getElem?_eq_some_iff.mp h).choose]
  apply BigSepL.bigSepL_eq
  intro i t _
  simp [show ¬ i + ts.length < ts.length by omega]

theorem lendsBuffers.append {P R : IProp GF} {ts us : List GoSlice}
    (hp : lendsBuffers P ts) (hr : lendsBuffers R us) :
    lendsBuffers (iprop(P ∗ R)) (ts ++ us) := by
  intro b G h
  have hq (f : Nat → List w64) : covers b (iprop((G ∗ preciseStorage ts f) ∗ R)) := by
    apply hr
    intro g
    have hc := h (fun i => if i < ts.length then f i else g (i-ts.length))
    rw [preciseStorage_append] at hc
    unfold covers at *
    iintro ⟨⟨HG, HQ⟩, HS⟩
    icases hc $$ [$HG $HQ $HS] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb; icases Hclose $$ Hb with ⟨HG, HQ, HS⟩; iframe
  have hq' : covers b (iprop((G ∗ R) ∗ P)) := by
    apply hp
    intro f
    unfold covers at *
    iintro ⟨⟨HG, HR⟩, HQ⟩
    icases hq f $$ [$HG $HQ $HR] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb; icases Hclose $$ Hb with ⟨⟨HG, HQ⟩, HR⟩; iframe
  unfold covers at *
  iintro ⟨HG, HP, HR⟩
  icases hq' $$ [$HG $HR $HP] with ⟨%ws, Hb, Hclose⟩
  iexists ws; iframe Hb
  iintro Hb; icases Hclose $$ Hb with ⟨⟨HG, HR⟩, HP⟩; iframe
theorem lendsBuffers.empty (P : IProp GF) : lendsBuffers P [] := by
  intro b G h
  unfold covers preciseStorage at *
  iintro ⟨HG, HP⟩
  icases h (fun _ => []) $$ [HG] with ⟨%ws, Hb, Hclose⟩
  · iframe HG; iapply BigSepL.bigSepL_nil.2; iempintro
  iexists ws; iframe Hb
  iintro Hb; icases Hclose $$ Hb with ⟨HG, -⟩; iframe

end Perennial.math.big
