/-
A run of `let:`s whose bound expressions are closed and evaluate to known values, as goose
translates a table such as `unicode`'s `_CaseRanges` (`var _CaseRanges = []CaseRange{...}`: a
`let:` per element constant, some of them themselves composite literals or conversions of untyped
constants, then the literal of the bound variables), stepped in one lemma (`wp_letChain_eval`) by
induction over the run, as `math/rand`'s `LetChain.lean` does for runs of `int64` constants.

The WP tactics step such a run one `let:` at a time and substitute each value into the rest of the
run (quadratic in the table's size: tens of minutes for `_CaseRanges`); here the values are
gathered in an environment (`envOfVals`), substituted once into the run's body.
-/
module

public import Perennial.Proof.unicode.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace unicode

section defs
variable [GooseExts] [GoGlobalContext]

/-- `let: x₀ := e₀ in ... let: xₙ := eₙ in body`. -/
def letChain : List (String × Expr) → Expr → Expr
  | [], body => body
  | (x, e) :: L, body => Let (BNamed x) e (letChain L body)

/-- The `let:`s at the head of `e`, as a list (the inverse of `letChain`, `letChain_reify`). -/
def reify : Expr → List (String × Expr)
  | App (Rec BAnon (BNamed x) b) e => (x, e) :: reify b
  | _ => []

/-- The expression after the `let:`s at the head of `e`. -/
def chainBody : Expr → Expr
  | App (Rec BAnon (BNamed _) b) _ => chainBody b
  | e => e

omit [GoGlobalContext] in
theorem letChain_reify (e : Expr) : letChain (reify e) (chainBody e) = e := by
  fun_induction reify e with
  | case1 x b e ih => simp only [chainBody, letChain, Let, Lam, ih]
  | case2 e h =>
    rw [chainBody.eq_2 e h]
    rfl

/-- The environment `σ` extended by the bindings of the run to the values `vs`, in order. -/
def envOfVals : List (String × Expr) → List val → (String → Option val) → String → Option val
  | (x, _) :: L, v :: vs, σ => envOfVals L vs (envIns x v σ)
  | _, _, σ => σ


omit [GoGlobalContext] in
/-- In a run whose names are distinct, a name is bound to its value. -/
theorem envOfVals_lookup :
    ∀ (L : List (String × Expr)) (vs : List val) (σ : String → Option val),
    (L.map Prod.fst).Nodup → L.length = vs.length →
    ∀ (i : Nat) (hi : i < L.length) (hv : i < vs.length), envOfVals L vs σ L[i].1 = some vs[i]
  | [], _, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (x, e) :: L, [], _, _, h, _, _, _ => by simp at h
  | (x, e) :: L, v :: vs, σ, hn, h, i, hi, hv => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [envOfVals]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      -- `x` is not rebound later in the run
      suffices ∀ (L' : List (String × Expr)) (vs' : List val) (σ' : String → Option val),
          x ∉ L'.map Prod.fst → σ' x = some v → envOfVals L' vs' σ' x = some v from
        this L vs _ hn.1 (by simp [envIns])
      intro L' vs' σ' hx hσ
      induction L' generalizing vs' σ' with
      | nil => cases vs' <;> exact hσ
      | cons p L' ih =>
        cases vs' with
        | nil => exact hσ
        | cons v' vs' =>
          simp only [envOfVals]
          simp only [List.map_cons, List.mem_cons, not_or] at hx
          exact ih vs' _ hx.2 (by simp [envIns, Ne.symm hx.1, hσ])
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact envOfVals_lookup L vs _ hn.2 (by simpa using h) i (by simpa using hi) (by simpa using hv)

omit [GoGlobalContext] in
/-- The values of the names of a run, in a run whose names are distinct. -/
theorem envOfVals_map (L : List (String × Expr)) (vs : List val) (σ : String → Option val)
    (d : val) (hn : (L.map Prod.fst).Nodup) (hl : L.length = vs.length) :
    (L.map Prod.fst).map (fun x => (envOfVals L vs σ x).getD d) = vs := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map]
  rw [envOfVals_lookup L vs σ hn hl i (by simpa using h1) h2, Option.getD_some]

/-! The literal of `_CaseRanges`: a `CaseRange` literal (`Lo`, `Hi`, `Delta`) per range, over the
run's variables, three per range. -/

/-- A `CaseRange` element of the literal. -/
def crKe (e0 e1 e2 : Expr) : keyed_element :=
  KeyedElement none (ElementLiteralValue
    [KeyedElement none (ElementExpression go.uint32 e0),
     KeyedElement none (ElementExpression go.uint32 e1),
     KeyedElement none (ElementExpression d.ty e2)])

/-- The elements over the variables `xs`. -/
def crKes : List String → List keyed_element
  | x0 :: x1 :: x2 :: xs => crKe (Var x0) (Var x1) (Var x2) :: crKes xs
  | _ => []

/-- The elements over the values `vs`. -/
def crKesV : List val → List keyed_element
  | v0 :: v1 :: v2 :: vs => crKe (Val v0) (Val v1) (Val v2) :: crKesV vs
  | _ => []

theorem substEnvKes_crKes (ρ : String → Option val) (d : val) :
    ∀ xs : List String, (∀ x ∈ xs, ∃ v, ρ x = some v) →
      substEnvKes ρ (crKes xs) = crKesV (xs.map fun x => (ρ x).getD d)
  | x0 :: x1 :: x2 :: xs, h => by
    obtain ⟨v0, h0⟩ := h x0 (by simp)
    obtain ⟨v1, h1⟩ := h x1 (by simp)
    obtain ⟨v2, h2⟩ := h x2 (by simp)
    simp only [crKes, List.map_cons, crKesV, crKe, substEnvKes, substEnvKe, substEnvOkey, substEnvEl,
      substEnv, h0, h1, h2, Option.getD_some]
    rw [substEnvKes_crKes ρ d xs (fun x hx => h x (by simp [hx]))]
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

/-- The run's value of a range's `Delta` (the literal `d{...}` as its `let:`s evaluate it). -/
abbrev dArr (t : CaseRangeT) : GoArray w32 3 :=
  array.mk 3 ((((List.replicate 3 (zero_val w32)).set 0 t.2.2.1).set (sint.nat (W64 (0 + 1)))
    t.2.2.2.1).set (sint.nat (W64 (0 + 1 + 1))) t.2.2.2.2)

omit [GooseExts] [GoGlobalContext] in
theorem dArr_eq (t : CaseRangeT) : dArr t = array.mk 3 [t.2.2.1, t.2.2.2.1, t.2.2.2.2] := rfl

/-- The values the run of `let:`s of `_CaseRanges`' literal binds: each range's `Lo`, `Hi`,
`Delta`. -/
def caseRangesLetVals : List val :=
  caseRangesTab.flatMap fun t => (#t.1 : val) :: (#t.2.1 : val) :: (#(dArr t) : val) :: []

/-- The fields of a range's literal, over values. -/
def crLit (v0 v1 v2 : val) : List keyed_element :=
  [KeyedElement none (ElementExpression go.uint32 (Val v0)),
   KeyedElement none (ElementExpression go.uint32 (Val v1)),
   KeyedElement none (ElementExpression d.ty (Val v2))]

theorem crKesV_flatMap (L : List CaseRangeT) (f g h : CaseRangeT → val) :
    crKesV (L.flatMap fun t => f t :: g t :: h t :: []) =
      L.map fun t => KeyedElement none (ElementLiteralValue (crLit (f t) (g t) (h t))) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, crKesV, List.map_cons, ih]
    rfl

/-- The fields of a `foldPair` literal (`caseOrbit`'s elements), over values. -/
def fpLit (v0 v1 : val) : List keyed_element :=
  [KeyedElement none (ElementExpression go.uint16 (Val v0)),
   KeyedElement none (ElementExpression go.uint16 (Val v1))]

/-- The fields of a `Range16` literal (`Lo`, `Hi`, `Stride`), as `_White_Space`'s literal has them. -/
def r16Lit (v0 v1 v2 : val) : List keyed_element :=
  [KeyedElement none (ElementExpression go.uint16 (Val v0)),
   KeyedElement none (ElementExpression go.uint16 (Val v1)),
   KeyedElement none (ElementExpression go.uint16 (Val v2))]

end defs

/-! The names of a run's bound variables (`$v0`, …, `$v983` for `_CaseRanges`) are distinct
(`wp_table_cr`'s `hn`). Deciding `Nodup` of the literal list in the kernel compares every pair of
names, character by character: 40 GB and two minutes for `_CaseRanges`' 984 (#729). They are in
increasing order, shorter first and then by characters, so a check of each adjacent pair
(`namesSorted`) is linear, and implies `Nodup` (`nodup_of_namesSorted`). The kernel reduces
`String.utf8ByteSize` and `String.toList` of a literal, not `String`'s own `<`. -/

/-- `a` before `b`: fewer bytes, or as many and its characters before `b`'s. -/
def nameLt (a b : String) : Bool :=
  Bool.or (decide (a.utf8ByteSize < b.utf8ByteSize))
    (decide (a.utf8ByteSize = b.utf8ByteSize) && decide (a.toList < b.toList))

/-- Each name of the list is `nameLt` the next. -/
def namesSorted : List String → Bool
  | a :: b :: t => nameLt a b && namesSorted (b :: t)
  | _ => true

theorem nameLt_irrefl (a : String) : nameLt a a = false := by
  simp [nameLt, List.lt_irrefl]

theorem nameLt_trans {a b c : String} (h₁ : nameLt a b = true) (h₂ : nameLt b c = true) :
    nameLt a c = true := by
  simp only [nameLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨h₁.trans h₂, List.lt_trans h₁' h₂'⟩

theorem namesSorted_lt {a : String} {t : List String} (h : namesSorted (a :: t) = true) :
    ∀ x ∈ t, nameLt a x = true := by
  induction t generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [namesSorted, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact nameLt_trans h.1 (ih h.2 x hx)

theorem nodup_of_namesSorted {l : List String} (h : namesSorted l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    refine List.nodup_cons.2 ⟨fun ha => ?_, ih ?_⟩
    · simpa [nameLt_irrefl] using namesSorted_lt h a ha
    · cases t with
      | nil => rfl
      | cons b t => simp only [namesSorted, Bool.and_eq_true] at h; exact h.2


section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- Every bound expression of the run is closed and evaluates to its value in `vs`. -/
inductive ChainEval : List (String × Expr) → List val → Prop
  | nil : ChainEval [] []
  | cons {x : String} {e : Expr} {v : val} {L : List (String × Expr)} {vs : List val} :
      (∀ Φ : val → IProp GF, Φ v ⊢ WP e {{ Φ }}) → v.isPanic = false → (∀ σ, substEnv σ e = e) →
      ChainEval L vs →
      ChainEval ((x, e) :: L) (v :: vs)

theorem ChainEval.length_eq {L : List (String × Expr)} {vs : List val}
    (h : ChainEval (GF := GF) L vs) : L.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

/-- **A run of `let:`s of closed expressions**: evaluating it is evaluating its body with the values
substituted, all at once. -/
theorem wp_letChain_eval :
    ∀ (L : List (String × Expr)) (vs : List val), ChainEval (GF := GF) L vs →
    ∀ (σ : String → Option val) (body : Expr) (Φ : val → IProp GF),
    WP (substEnv (envOfVals L vs σ) body) {{ Φ }} ⊢ WP (substEnv σ (letChain L body)) {{ Φ }}
  | [], [], _, σ, body, Φ => by simp only [envOfVals, letChain]; exact .rfl
  | (x, e) :: L, v :: vs, h, σ, body, Φ => by
    cases h with
    | cons hw hnp hc hL =>
    rw [show envOfVals ((x, e) :: L) (v :: vs) σ = envOfVals L vs (envIns x v σ) from rfl]
    iintro H
    simp only [letChain, Let, Lam, substEnv, hc]
    wp_bind e
    iapply hw
    wp_pure
    wp_pure
    rw [show envDel BAnon (envDel (BNamed x) σ) = envDel (BNamed x) σ from rfl, subst_substEnv]
    iapply wp_letChain_eval L vs hL (envIns x v σ) body Φ
    iexact H

/-- **A table**: `e`, a run of `let:`s of closed expressions with the values `vs`, evaluates as
its body with the values substituted. -/
theorem wp_table (e : Expr) (vs : List val) (h : ChainEval (GF := GF) (reify e) vs)
    (Φ : val → IProp GF) :
    WP (substEnv (envOfVals (reify e) vs envNil) (chainBody e)) {{ Φ }} ⊢ WP e {{ Φ }} := by
  have he := letChain_reify e
  iintro H
  conv => rhs; rw [← he, ← substEnv_nil (letChain _ _)]
  iapply wp_letChain_eval (reify e) vs h envNil (chainBody e) Φ
  iexact H

/-- **The table `_CaseRanges`**: its run of `let:`s binds the values `vs` to the distinct variables
`names`, and its body is the slice literal of `CaseRange` literals over them; then it evaluates as
the literal over the values. -/
theorem wp_table_cr (e : Expr) (vs : List val) (names : List String) (st : go.GoType)
    (h : ChainEval (GF := GF) (reify e) vs) (hnames : (reify e).map Prod.fst = names)
    (hn : names.Nodup)
    (hb : chainBody e = App (Val (GoInstruction (CompositeLiteral st))) (LiteralValue (crKes names)))
    (Φ : val → IProp GF) :
    WP (App (Val (GoInstruction (CompositeLiteral st))) (LiteralValue (crKesV vs))) {{ Φ }} ⊢
      WP e {{ Φ }} := by
  have hl : (reify e).length = vs.length := h.length_eq
  have hn' : ((reify e).map Prod.fst).Nodup := hnames ▸ hn
  iintro H
  iapply wp_table e vs h Φ
  rw [hb, ← hnames]
  simp only [substEnv]
  rw [substEnvKes_crKes _ #() _ (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_map]
      exact ⟨_, envOfVals_lookup _ vs envNil hn' hl i (by simpa using hi) (by simp at hi; omega)⟩),
    envOfVals_map _ vs envNil #() hn' hl]
  iexact H

omit [GooseSemantics] in
theorem wp_crLit [GooseSemantics] [sem : go.Semantics] [package_sem : unicode.Assumptions] (lo hi : w32) (dv : GoArray w32 3) (Ψ : val → IProp GF) :
    Ψ #(CaseRange.mk lo hi dv) ⊢
      WP (App (Val (GoInstruction (CompositeLiteral CaseRange.ty))) (LiteralValue (crLit #lo #hi #dv)))
        {{ Ψ }} := by
  iintro H
  unfold crLit
  wp_auto
  iexact H

omit [GooseSemantics] in
theorem wp_fpLit [GooseSemantics] [sem : go.Semantics] [package_sem : unicode.Assumptions]
    (a b : w16) (Ψ : val → IProp GF) :
    Ψ #(foldPair.mk a b) ⊢
      WP (App (Val (GoInstruction (CompositeLiteral foldPair.ty))) (LiteralValue (fpLit #a #b)))
        {{ Ψ }} := by
  iintro H
  unfold fpLit
  wp_auto
  iexact H

omit [GooseSemantics] in
theorem wp_r16Lit [GooseSemantics] [sem : go.Semantics] [package_sem : unicode.Assumptions]
    (lo hi st : w16) (Ψ : val → IProp GF) :
    Ψ #(Range16.mk lo hi st) ⊢
      WP (App (Val (GoInstruction (CompositeLiteral Range16.ty))) (LiteralValue (r16Lit #lo #hi #st)))
        {{ Ψ }} := by
  iintro H
  unfold r16Lit
  wp_auto
  iexact H

end wps

section array_lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

/-- An element of an array literal that is itself a composite literal `l`. -/
def litKE (l : List keyed_element) : keyed_element := KeyedElement none (ElementLiteralValue l)

theorem wp_arrayLit_set_lit {s : Stuckness} {E : CoPset} (n : Int) (t : go.GoType) {V : Type}
    (e0 : Expr) (acc : List V) (i : Int) (x : V) (l : List keyed_element)
    (he0 : ∀ Ψ : val → IProp GF, Ψ #(array.mk n acc) ⊢ WP e0 @ s; E {{ Ψ }})
    (hl : ∀ Ψ : val → IProp GF, Ψ #x ⊢
      WP (App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue l)) @ s; E {{ Ψ }})
    (Φ : val → IProp GF) :
    Φ #(array.mk n (acc.set (sint.nat (W64 i)) x)) ⊢
      WP gl(ArraySet (e0, (#(W64 i), CompositeLiteral t (LiteralValue l)))) @ s; E {{ Φ }} := by
  refine .trans ?_ (wp_bind (fill [EctxItem.PairLCtx (Pair (Val #(W64 i))
    (App (Val (GoInstruction (GoInstruction.CompositeLiteral t))) (LiteralValue l))),
    EctxItem.AppRCtx (Val (GoInstruction GoInstruction.ArraySet))]))
  refine .trans ?_ (he0 _)
  change _ ⊢ WP gl(ArraySet (Val #(array.mk n acc),
    (#(W64 i), CompositeLiteral t (LiteralValue l)))) @ s; E {{ Φ }}
  iintro HΦ
  wp_bind (App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue l))
  iapply hl
  wp_pures
  iexact HΦ

theorem wp_arrayLit_fold_lit {s : Stuckness} {E : CoPset} (n : Int) (t : go.GoType) {V : Type}
    (F : Int × Expr → keyed_element → Int × Expr)
    (hF : ∀ (i : Int) (e : Expr) (l : List keyed_element), F (i, e) (litKE l) =
      (i + 1, gl(ArraySet (e, (#(W64 i), CompositeLiteral t (LiteralValue l)))))) :
    ∀ (ls : List (List keyed_element)) (xs : List V), ls.length = xs.length →
      (∀ j (h1 : j < ls.length) (h2 : j < xs.length), ∀ Ψ : val → IProp GF, Ψ #xs[j] ⊢
        WP (App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue ls[j])) @ s; E {{ Ψ }}) →
      ∀ (i : Int) (e0 : Expr) (acc : List V),
      (∀ Ψ : val → IProp GF, Ψ #(array.mk n acc) ⊢ WP e0 @ s; E {{ Ψ }}) →
      ∀ Φ : val → IProp GF, Φ #(array.mk n (arrayLitSets acc i xs)) ⊢
        WP (List.foldl F (i, e0) (ls.map litKE)).2 @ s; E {{ Φ }}
  | [], [], _, _, _, _, _, he0, Φ => he0 Φ
  | [], _ :: _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _, _ => by simp at h
  | l :: ls, x :: xs, h, hel, i, e0, acc, he0, Φ => by
    simp only [List.map_cons, List.foldl_cons, hF, arrayLitSets]
    exact wp_arrayLit_fold_lit n t F hF ls xs (by simpa using h)
      (fun j h1 h2 => hel (j + 1) (by simpa using h1) (by simpa using h2)) (i + 1) _ _
      (fun Ψ => wp_arrayLit_set_lit n t e0 acc i x l he0 (hel 0 (by simp) (by simp)) Ψ) Φ

/-- **An array literal of composite literals**, each evaluating to the value `xs[j]`. -/
theorem wp_array_lit_lits {s : Stuckness} {E : CoPset} (n : Int) (t : go.GoType) {V : Type}
    {zv : ZeroVal V} [TypeRepr t V] (ls : List (List keyed_element)) (xs : List V)
    (kvs : List keyed_element) (hkvs : kvs = ls.map litKE) (hl : ls.length = xs.length) (hlen : xs.length = n.toNat) (hn : n.toNat < 2 ^ 63)
    (hel : ∀ j (h1 : j < ls.length) (h2 : j < xs.length), ∀ Ψ : val → IProp GF, Ψ #xs[j] ⊢
      WP (App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue ls[j])) @ s; E {{ Ψ }})
    (Φ : val → IProp GF) :
    Φ #(array.mk n xs) ⊢
      WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType n t))))
        (Val (LiteralValueV kvs))) @ s; E {{ Φ }} := by
  subst hkvs
  refine .trans ?_ ((pure_wp_go_step_det (G := G) (L := L) _ _ _).pure_wp_wp s E Φ [] rfl)
  have he0 : ∀ Ψ : val → IProp GF,
      Ψ #(array.mk n (List.replicate n.toNat (zero_val V))) ⊢
        WP (GoZeroVal (go.ArrayType n t) #() : Expr) @ s; E {{ Ψ }} := by
    intro Ψ
    iintro H
    wp_pures
    iexact H
  have hfin : arrayLitSets (List.replicate n.toNat (zero_val V)) 0 xs = xs := by
    have := arrayLitSets_eq (zero_val V) xs [] n.toNat (by omega) (by simp; omega)
    simp only [List.nil_append, List.length_nil, Int.natCast_zero] at this
    rw [this, show n.toNat - xs.length = 0 by omega, List.replicate_zero, List.append_nil]
  iintro H
  inext
  iintro -
  dsimp only [fill, List.foldl]
  iapply (wp_arrayLit_fold_lit (s := s) (E := E) n t _ (fun _ _ _ => rfl) ls xs hl hel 0 _ _ he0 Φ)
  rw [hfin]
  iexact H

end array_lit

end unicode

end Perennial
