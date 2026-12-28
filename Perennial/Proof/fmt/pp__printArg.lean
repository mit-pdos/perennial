/-
The proof of `fmt.(*pp).printArg`.
-/
module

public import Perennial.Spec.fmt.pp__printArg
public import Perennial.Spec.fmt.pp__fmtBool
public import Perennial.Spec.fmt.pp__fmtInteger
public import Perennial.Spec.fmt.pp__fmtString
public import Perennial.Spec.fmt.pp__fmtBytes
public import Perennial.Spec.fmt.pp__handleMethods
public import Perennial.Spec.fmt.pp__printValue
public import Perennial.Spec.fmt.fmt__padString
public import Perennial.Spec.reflect.ValueOf
public import Perennial.Proof.fmt.OutLemmas
public import Perennial.Proof.fmt.ValueTreeLemmas

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! Integer conversions of `printArg`'s type switch (`uint64(f)`). -/

theorem fmt.sint_Z_W64_sint_Z_w8 (n : w8) : sint.Z (W64 (sint.Z n)) = sint.Z n := by word
theorem fmt.sint_Z_W64_sint_Z_w16 (n : w16) : sint.Z (W64 (sint.Z n)) = sint.Z n := by word
theorem fmt.sint_Z_W64_sint_Z_w32 (n : w32) : sint.Z (W64 (sint.Z n)) = sint.Z n := by word
theorem fmt.uint_Z_W64_uint_Z_w8 (n : w8) : uint.Z (W64 (uint.Z n)) = uint.Z n := by word
theorem fmt.uint_Z_W64_uint_Z_w16 (n : w16) : uint.Z (W64 (uint.Z n)) = uint.Z n := by word
theorem fmt.uint_Z_W64_uint_Z_w32 (n : w32) : uint.Z (W64 (uint.Z n)) = uint.Z n := by word

namespace fmt

/-- What `fmtInteger` writes for an integer directive is what Go writes for it. -/
theorem Mod.Out_int {md : Mod} {v : w8} (z : Int) (h : md.IntOk v) :
    md.Out v (.int z) (md.intOut v z) := by
  cases md with
  | prec p => exact PrecOut.int p v z
  | plusV =>
    obtain rfl : v = verb_v := h
    exact PlusOut.int z
  | width zw =>
    obtain ⟨hv, -⟩ := h
    simp only [Mod.Out, Mod.intOut]
    rcases hv with rfl | rfl | rfl
    · rw [show verbBase verb_d = 10 by decide, show decide (verb_d = verb_X) = false by decide,
        widthPad_false _ _ _ (Or.inl rfl)]
      exact DirOut.int_d _ _
    · rw [show verbBase verb_v = 10 by decide, show decide (verb_v = verb_X) = false by decide,
        widthPad_false _ _ _ (Or.inl rfl)]
      exact DirOut.int_v _ _
    · rw [show verbBase verb_x = 16 by decide, show decide (verb_x = verb_X) = false by decide,
        widthPad_false _ _ _ (Or.inr rfl)]
      exact DirOut.int_x _ _

/-- A directive of the verified subset of an argument that is not an integer has no width and no
precision: it is `%verb` or `%+v`, which write the same but for a tree. -/
theorem Mod.ok_simple [GooseExts] {md : Mod} {v : w8} {a : Arg} (h : md.Ok v a) (hi : ∀ z, a ≠ .int z) :
    ∃ plus : Bool, md.flags = vFlags plus ∧ md.wid = W64 0 ∧ md.precW = W64 0 ∧ DirOk none v a ∧
      (∀ bs dq, a = .bytes bs dq → plus = false) ∧
      (∀ o, (∀ t l, a ≠ .tree t l) → DirOut none v a o → md.Out v a o) ∧
      ∀ t l, a = .tree t l → md.Out v a (t.textV plus) := by
  rcases md with (_ | N) | _ | pr
  · refine ⟨false, rfl, rfl, rfl, h, fun _ _ _ => rfl, fun _ _ h => h, ?_⟩
    rintro t l rfl
    obtain rfl : v = verb_v := h
    exact DirOut.tree_v t l
  · cases a <;> first | exact absurd rfl (hi _) | exact h.elim
  · refine ⟨true, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · cases a <;> first | exact h.elim | exact h | exact Or.inl h | exact Or.inr (Or.inl h) |
        exact absurd rfl (hi _)
    · rintro bs dq rfl; exact h.elim
    · intro o ht hd
      cases a with
      | nil => cases hd; exact .nil
      | bool b => obtain rfl : v = verb_v := h; cases hd; exact .bool b
      | int z => exact absurd rfl (hi z)
      | str s => obtain rfl : v = verb_v := h; cases hd; exact .str _
      | bytes => exact h.elim
      | method P => obtain rfl : v = verb_v := h; cases hd with | method_v _ _ hs => exact .method _ _ hs
      | tree t l => exact absurd rfl (ht t l)
    · rintro t l rfl
      obtain rfl : v = verb_v := h
      exact .tree t l
  · cases a <;> first | exact absurd rfl (hi _) | exact h.elim

theorem StrOut.dirOut_str {v : w8} {s o : GoString} (h : StrOut v s o)
    (hv : v = verb_s ∨ v = verb_v ∨ v = verb_x ∨ v = verb_q) : DirOut none v (.str s) o := by
  rcases hv with rfl | rfl | rfl | rfl
  · rcases h with h | rfl
    · exact absurd h (by decide)
    · exact DirOut.str_s _
  · rcases h with h | rfl
    · exact absurd h (by decide)
    · exact DirOut.str_v _
  · rcases h with h | rfl
    · exact absurd h (by decide)
    · exact DirOut.str_x _
  · exact DirOut.str_q _ _

theorem StrOut.dirOut_method {v : w8} {P : GoString → Prop} {s o : GoString} (h : StrOut v s o)
    (hs : P s) (hv : v = verb_s ∨ v = verb_v ∨ v = verb_x ∨ v = verb_q) :
    DirOut none v (.method P) o := by
  rcases hv with rfl | rfl | rfl | rfl
  · rcases h with h | rfl
    · exact absurd h (by decide)
    · exact DirOut.method_s _ _ hs
  · rcases h with h | rfl
    · exact absurd h (by decide)
    · exact DirOut.method_v _ _ hs
  · rcases h with h | rfl
    · exact absurd h (by decide)
    · exact DirOut.method_x _ _ hs
  · exact DirOut.method_q _ _ _ hs

theorem Mod.flags_sharpV [GooseExts] (md : Mod) : md.flags.sharpV' = false := by
  cases md with
  | width zw => cases zw <;> rfl
  | plusV | prec _ => rfl

end fmt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

set_option maxHeartbeats 4000000 in
/-- Named signed integer argument formatted via `handleMethods = false` -> `reflect.ValueOf` ->
`printValue`. -/
private theorem wp_printArg_named_signed
    [go.IsUnderlying go.complex64 go.complex64] [go.IsUnderlying go.complex128 go.complex128]
    {z64 z128 : val} [go.IsGoStepPureDet (GoZeroVal go.complex64) #() (Val z64)]
    [go.IsGoStepPureDet (GoZeroVal go.complex128) #() (Val z128)]
    (hz64 : z64.isPanic = false) (hz128 : z128.isPanic = false)
    (wp_handleMethods : fmt.pp.handleMethods.spec (GF := GF) (hG := hG))
    (wp_ValueOf : reflect.ValueOf.spec (GF := GF) (hG := hG))
    (wp_printValue : fmt.pp.printValue.spec (GF := GF) (hG := hG))
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [IntoValTyped (GF := GF) V T] (k : Nat) (x : V) (y : w64)
    [go.IsGoStepPureDet (Convert T go.int64) #x (Val #y)]
    (hnm : fmt.NoMethodType T) (hk : go.kindOf u = some k)
    (hkmem : W64 k ∈ [W64 2, W64 3, W64 4, W64 5, W64 6])
    (hk17 : k ≠ 17) (hk25 : k ≠ 25) (hdir : reflect.directKind k = false)
    (hk31 : (W64 k ||| W64 128) &&& W64 31 = W64 k)
    (hni : go.isInterfaceType u = false) (hnn : go.isUntypedNil u = false)
    (heT : go.convertExposed T = false)
    (p : Loc) (bs : GoString) (md : fmt.Mod) (verb : w8) (hio : md.IntOk verb) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        fmt.isPrinter p bs md.flags md.wid md.precW }}
      (App (App (Val (p @!! go.GoType.PointerType fmt.pp.ty @!! go!"printArg"))
        (Val #(interface.mkOk T #x))) (Val #(W32 (uint.nat verb))))
    {{ RET #(); fmt.isPrinter p (bs ++ md.intOut verb (sint.Z y)) md.flags md.wid md.precW }} := by
  haveI : go.NotLayoutModelled T := ⟨hnm.2.1⟩
  have hverb : verb ≠ W8 112 ∧ verb ≠ W8 84 ∧ verb ≠ W8 119 := by
    have hv4 : verb = fmt.verb_d ∨ verb = fmt.verb_v ∨ verb = fmt.verb_x ∨ verb = fmt.verb_X := by
      cases md with
      | width zw => rcases hio.1 with h | h | h <;> simp [h]
      | plusV => exact Or.inr (Or.inl hio)
      | prec pr => exact hio.1
    rcases hv4 with rfl | rfl | rfl | rfl <;> decide
  have hne112 : W32 (uint.nat verb : Int) ≠ W32 112 := by intro h; apply hverb.1; word
  have hne84 : W32 (uint.nat verb : Int) ≠ W32 84 := by intro h; apply hverb.2.1; word
  have hsw := hnm.1
  simp only [fmt.SwitchType, not_or] at hsw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hsw
  wp_start as Hp
  iunfold fmt.isPrinter at Hp
  icases Hp with ⟨%x0, Hp⟩
  iunfold fmt.isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  rw [decide_eq_false hne84]
  wp_auto
  rw [decide_eq_false hne112]
  repeat' (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, ↓reduceIte, decide_false])
  wp_apply (wp_handleMethods.2.1 p (interface.mkOk T #x) ⟨T, #x⟩ bs md.flags md.wid md.precW verb
    rfl hnm.2.2 md.flags_sharpV hverb.2.2) $$
    [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
  · unfold fmt.isPrinterA; iframe
  have hdi : reflect.directIfaceN 1 T = some false := by
    rw [← hdir]
    exact reflect.directIfaceN_of_kind (t := T) (u := u) 0 hk hk17 hk25
  wp_apply (wp_ValueOf.2.1 (V := V) (t := T) (u := u) k 1 x hk hdi hni) as %q Hq
  try wp_auto
  wp_apply (wp_printValue.2.1 (V := V) (T := T) (u := u) p q (DFrac.own 1) x y _ bs md verb
    hni hnn heT ⟨rfl, hk31⟩ hkmem hio) $$ [Hp Hq] as ⟨Hp, -⟩
  · iframe Hq; unfold fmt.isPrinter; iexists _; iexact Hp
  iapply HΦ
  unfold fmt.isPrinter; iexists _; iexact Hp

set_option maxHeartbeats 4000000 in
/-- Named unsigned integer argument formatted via `handleMethods = false` -> `reflect.ValueOf` ->
`printValue`. -/
private theorem wp_printArg_named_unsigned
    [go.IsUnderlying go.complex64 go.complex64] [go.IsUnderlying go.complex128 go.complex128]
    {z64 z128 : val} [go.IsGoStepPureDet (GoZeroVal go.complex64) #() (Val z64)]
    [go.IsGoStepPureDet (GoZeroVal go.complex128) #() (Val z128)]
    (hz64 : z64.isPanic = false) (hz128 : z128.isPanic = false)
    (wp_handleMethods : fmt.pp.handleMethods.spec (GF := GF) (hG := hG))
    (wp_ValueOf : reflect.ValueOf.spec (GF := GF) (hG := hG))
    (wp_printValue : fmt.pp.printValue.spec (GF := GF) (hG := hG))
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [IntoValTyped (GF := GF) V T] (k : Nat) (x : V) (y : w64)
    [go.IsGoStepPureDet (Convert T go.uint64) #x (Val #y)]
    (hnm : fmt.NoMethodType T) (hk : go.kindOf u = some k)
    (hkmem : W64 k ∈ [W64 7, W64 8, W64 9, W64 10, W64 11, W64 12])
    (hk17 : k ≠ 17) (hk25 : k ≠ 25) (hdir : reflect.directKind k = false)
    (hk31 : (W64 k ||| W64 128) &&& W64 31 = W64 k)
    (hni : go.isInterfaceType u = false) (hnn : go.isUntypedNil u = false)
    (heT : go.convertExposed T = false)
    (p : Loc) (bs : GoString) (md : fmt.Mod) (verb : w8) (hio : md.IntOk verb) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        fmt.isPrinter p bs md.flags md.wid md.precW }}
      (App (App (Val (p @!! go.GoType.PointerType fmt.pp.ty @!! go!"printArg"))
        (Val #(interface.mkOk T #x))) (Val #(W32 (uint.nat verb))))
    {{ RET #(); fmt.isPrinter p (bs ++ md.intOut verb (uint.Z y)) md.flags md.wid md.precW }} := by
  haveI : go.NotLayoutModelled T := ⟨hnm.2.1⟩
  have hverb : verb ≠ W8 112 ∧ verb ≠ W8 84 ∧ verb ≠ W8 119 := by
    have hv4 : verb = fmt.verb_d ∨ verb = fmt.verb_v ∨ verb = fmt.verb_x ∨ verb = fmt.verb_X := by
      cases md with
      | width zw => rcases hio.1 with h | h | h <;> simp [h]
      | plusV => exact Or.inr (Or.inl hio)
      | prec pr => exact hio.1
    rcases hv4 with rfl | rfl | rfl | rfl <;> decide
  have hne112 : W32 (uint.nat verb : Int) ≠ W32 112 := by intro h; apply hverb.1; word
  have hne84 : W32 (uint.nat verb : Int) ≠ W32 84 := by intro h; apply hverb.2.1; word
  have hsw := hnm.1
  simp only [fmt.SwitchType, not_or] at hsw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hsw
  wp_start as Hp
  iunfold fmt.isPrinter at Hp
  icases Hp with ⟨%x0, Hp⟩
  iunfold fmt.isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  rw [decide_eq_false hne84]
  wp_auto
  rw [decide_eq_false hne112]
  repeat' (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, ↓reduceIte, decide_false])
  wp_apply (wp_handleMethods.2.1 p (interface.mkOk T #x) ⟨T, #x⟩ bs md.flags md.wid md.precW verb
    rfl hnm.2.2 md.flags_sharpV hverb.2.2) $$
    [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
  · unfold fmt.isPrinterA; iframe
  have hdi : reflect.directIfaceN 1 T = some false := by
    rw [← hdir]
    exact reflect.directIfaceN_of_kind (t := T) (u := u) 0 hk hk17 hk25
  wp_apply (wp_ValueOf.2.1 (V := V) (t := T) (u := u) k 1 x hk hdi hni) as %q Hq
  try wp_auto
  wp_apply (wp_printValue.2.2.1 (V := V) (T := T) (u := u) p q (DFrac.own 1) x y _ bs md verb
    hni hnn heT ⟨rfl, hk31⟩ hkmem hio) $$ [Hp Hq] as ⟨Hp, -⟩
  · iframe Hq; unfold fmt.isPrinter; iexists _; iexact Hp
  iapply HΦ
  unfold fmt.isPrinter; iexists _; iexact Hp

set_option maxHeartbeats 4000000 in
/-- An argument that `fmt` prints by reflection (`HoldsTree`), under `%v` or `%+v`: `handleMethods = false` ->
`reflect.ValueOf` -> `printValue`. -/
private theorem wp_printArg_tree
    [go.IsUnderlying go.complex64 go.complex64] [go.IsUnderlying go.complex128 go.complex128]
    {z64 z128 : val} [go.IsGoStepPureDet (GoZeroVal go.complex64) #() (Val z64)]
    [go.IsGoStepPureDet (GoZeroVal go.complex128) #() (Val z128)]
    (hz64 : z64.isPanic = false) (hz128 : z128.isPanic = false)
    (wp_handleMethods : fmt.pp.handleMethods.spec (GF := GF) (hG := hG))
    (wp_ValueOf : reflect.ValueOf.spec (GF := GF) (hG := hG))
    (wp_printValue : fmt.pp.printValue.spec (GF := GF) (hG := hG))
    {T : go.GoType} (X : fmt.GoVal (GF := GF) T) (t : fmt.Tree) (R : IProp GF)
    (hnm : fmt.NoMethodType T)
    (hni : go.isInterfaceType (_root_.Perennial.underlying T) = false)
    (hat : t.At 0) (h : fmt.HoldsTree (W64 0) T X t R) (p : Loc) (bs : GoString) (plus : Bool)
    (verb : w8) (hverb : verb = fmt.verb_v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        fmt.isPrinter p bs (fmt.vFlags plus) (W64 0) (W64 0) ∗ R }}
      (App (App (Val (p @!! go.GoType.PointerType fmt.pp.ty @!! go!"printArg"))
        (Val #(interface.mkOk T #X.x))) (Val #(W32 (uint.nat verb))))
    {{ RET #(); fmt.isPrinter p (bs ++ t.textV plus) (fmt.vFlags plus) (W64 0) (W64 0) ∗ R }} := by
  have hne : verb ≠ W8 112 ∧ verb ≠ W8 84 ∧ verb ≠ W8 119 := by rw [hverb]; decide
  have hne112 : W32 (uint.nat verb : Int) ≠ W32 112 := by intro h; apply hne.1; word
  have hne84 : W32 (uint.nat verb : Int) ≠ W32 84 := by intro h; apply hne.2.1; word
  have wp_pv := wp_printValue.2.2.2.2 X t R p
  rw [← hverb] at wp_pv
  haveI : go.NotLayoutModelled T := ⟨hnm.2.1⟩
  haveI := X.intoValTyped
  haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
  obtain ⟨k, hkind⟩ := h.kind
  obtain ⟨n, d, hd⟩ := h.direct hni
  have hkl := reflect.kindOf_lt hkind
  have hsw := hnm.1
  simp only [fmt.SwitchType, not_or] at hsw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hsw
  wp_start as ⟨Hp, HR⟩
  iunfold fmt.isPrinter at Hp
  icases Hp with ⟨%x0, Hp⟩
  iunfold fmt.isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  rw [decide_eq_false hne84]
  wp_auto
  rw [decide_eq_false hne112]
  repeat' (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, ↓reduceIte, decide_false])
  wp_apply (wp_handleMethods.2.1 p (interface.mkOk T #X.x) ⟨T, #X.x⟩ bs (fmt.vFlags plus) (W64 0) (W64 0)
    verb rfl hnm.2.2 rfl hne.2.2) $$
    [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
  · unfold fmt.isPrinterA; iframe
  have hb : ∀ k : Nat, k < 27 → W64 k &&& W64 31 = W64 k ∧ W64 k &&& W64 512 = W64 0 ∧
      W64 k &&& W64 128 = W64 0 ∧ W64 k &&& W64 96 = W64 0 ∧
      (W64 k ||| W64 128) &&& W64 31 = W64 k ∧ (W64 k ||| W64 128) &&& W64 512 = W64 0 ∧
      (W64 k ||| W64 128) &&& W64 128 ≠ W64 0 ∧ (W64 k ||| W64 128) &&& W64 96 = W64 0 := by decide
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb k hkl
  cases d
  · wp_apply (wp_ValueOf.2.1 (V := X.V) (t := T) k n X.x hkind hd hni) as %q Hq
    ihave ⟨Hv, -⟩ := reflect.Value.holds_var (v := reflect.Value.mk (go.tok T)
      (interface.mkOk (go.PointerType T) #q) (W64 k ||| W64 128)) rfl hkind b5 b6 b7 rfl $$ Hq
    try wp_auto
    have hnp : t.isPtr = true → (W64 k ||| W64 128 : w64) &&& W64 128 = W64 0 := by
      intro hp
      have h22 : k = 22 := h.ptr_kind hp hkind
      subst h22
      haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
      exact absurd (reflect.directIfaceN_det hd
        (reflect.directIfaceN_of_kind (t := T) (u := _root_.Perennial.underlying T) 0 hkind
          (by omega) (by omega))) (by decide)
    wp_apply (wp_pv _ (DFrac.own 1) bs plus 0 (by rw [b8]; exact h) hat hnp) $$
      [Hp Hv HR] as ⟨Hp, -, HR⟩
    · iframe Hv HR; unfold fmt.isPrinter; iexists _; iexact Hp
    iapply HΦ
    iframe
  · wp_apply (wp_ValueOf.1 (t := T) k n (#X.x) hkind hd)
    try wp_auto
    wp_apply (wp_pv _ (DFrac.own 1) bs plus 0 (by rw [b4]; exact h) hat (fun _ => b3)) $$
      [Hp HR] as ⟨Hp, -, HR⟩
    · iframe HR
      isplitl
      · unfold fmt.isPrinter; iexists _; iexact Hp
      unfold reflect.Value.holds
      isplitr
      · ipureintro; exact ⟨rfl, ⟨k, hkind, b1⟩, b2⟩
      ileft
      ipureintro
      exact ⟨⟨n, hd⟩, b3, rfl⟩
    iapply HΦ
    iframe

set_option maxHeartbeats 4000000 in
/-- `printArg`'s spec, given what the semantics lacks for `complex64` and `complex128`: their
underlying types and zero values, without which `arg.(complex64)` (`TypeAssert2 go.complex64`,
`type_assert2_interface_step`) does not step, so the type switch is stuck for every argument
whose case comes after `float64`'s (integers, strings, `[]byte`, methods, named primitives). Only
the failing assertion is used (the zero value `z64`/`z128` is discarded), so any such rules
discharge the premises. -/
theorem fmt.pp.printArg.wp_proof_of_complex
    [go.IsUnderlying go.complex64 go.complex64] [go.IsUnderlying go.complex128 go.complex128]
    {z64 z128 : val} [go.IsGoStepPureDet (GoZeroVal go.complex64) #() (Val z64)]
    [go.IsGoStepPureDet (GoZeroVal go.complex128) #() (Val z128)]
    (hz64 : z64.isPanic = false) (hz128 : z128.isPanic = false)
    (wp_fmtBool : fmt.pp.fmtBool.spec (GF := GF) (hG := hG))
    (wp_fmtInteger : fmt.pp.fmtInteger.spec (GF := GF) (hG := hG))
    (wp_fmtString : fmt.pp.fmtString.spec (GF := GF) (hG := hG))
    (wp_fmtBytes : fmt.pp.fmtBytes.spec (GF := GF) (hG := hG))
    (wp_handleMethods : fmt.pp.handleMethods.spec (GF := GF) (hG := hG))
    (wp_printValue : fmt.pp.printValue.spec (GF := GF) (hG := hG))
    (wp_padString : fmt.fmt.padString.spec (GF := GF) (hG := hG))
    (wp_ValueOf : reflect.ValueOf.spec (GF := GF) (hG := hG)) :
    fmt.pp.printArg.spec (GF := GF) (hG := hG) :=
    fun p arg a bs md verb hok => by
  cases a with
  | tree t lent =>
    obtain ⟨plus, hmf, hmw, hmp, hok, hplus, hout, htree⟩ := Mod.ok_simple hok (by simp)
    simp only [DirOk] at hok
    rw [hmf, hmw, hmp]
    subst hok
    iintro %Φ ⟨#Hpkg, Hp, Ha⟩ HΦ
    iunfold isArg at Ha
    icases Ha with ⟨%T, %X, %R, %Ha, HR⟩
    obtain ⟨rfl, hnm, hni, hat, h, rfl⟩ := Ha
    wp_apply (wp_printArg_tree hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue X t R hnm hni hat h
      p bs plus verb_v rfl) $$ [$Hp $HR] as ⟨Hp, HR⟩
    iapply HΦ
    iexists t.textV plus
    isplitr
    · ipureintro; exact htree _ _ rfl
    iframe Hp
    unfold isArg
    iexists T, X, R
    iframe HR
    ipureintro
    exact ⟨rfl, hnm, hni, hat, h, rfl⟩
  | nil =>
    obtain ⟨plus, hmf, hmw, hmp, hok, hplus, hout, htree⟩ := Mod.ok_simple hok (by simp)
    simp only [DirOk] at hok
    rw [hmf, hmw, hmp]
    subst hok
    wp_start as ⟨Hp, Ha⟩
    iunfold isArg at Ha
    icases Ha with %Ha
    subst Ha
    iunfold isPrinter at Hp
    icases Hp with ⟨%x0, Hp⟩
    iunfold isPrinterA at Hp
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_auto
    rw [show (nilAngleString : val) = #nilAngle from rfl]
    wp_apply (wp_padString _ _ (vFlags plus) (W64 0) (W64 0) _ nilAngle (Or.inr rfl)) $$ [$Hfmt $Hbuf] as ⟨Hfmt, Hbuf⟩
    iapply HΦ
    iexists nilAngle
    isplitr
    · ipureintro; exact hout _ (by simp) DirOut.nil_v
    isplitl
    · unfold isPrinter isPrinterA; iexists _; iframe
    simp only [isArg]
    itrivial
  | bool b =>
    obtain ⟨plus, hmf, hmw, hmp, hok, hplus, hout, htree⟩ := Mod.ok_simple hok (by simp)
    simp only [DirOk] at hok
    rw [hmf, hmw, hmp]
    iintro %Φ ⟨#Hpkg, Hp, Ha⟩ HΦ
    iunfold isArg at Ha
    icases Ha with %Ha
    cases Ha with
    | bool =>
      have hfb := wp_fmtBool p (interface.mkOk go.bool #b) bs plus (W64 0) (W64 0) b verb hok
      rcases hok with rfl | rfl
      all_goals
        first
          | rw [show (W32 (uint.nat verb_v : Int) : w32) = W32 118 from rfl] at hfb ⊢
          | rw [show (W32 (uint.nat verb_t : Int) : w32) = W32 116 from rfl] at hfb ⊢
        wp_method_call; wp_call
        iunfold isPrinter at Hp
        icases Hp with ⟨%x0, Hp⟩
        iunfold isPrinterA at Hp
        icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
        wp_auto
        wp_apply hfb $$
          [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
        · unfold isPrinterA; iframe
        iapply HΦ
        iexists _
        isplitr
        · ipureintro; first | exact hout _ (by simp) (DirOut.bool_v b) | exact hout _ (by simp) (DirOut.bool_t b)
        isplitl [Hp]
        · unfold isPrinter; iexists _; iexact Hp
        simp only [isArg]; ipureintro; exact BoolArg.bool b
    | @named T hTu _ hnm =>
      haveI : go.NotLayoutModelled T := ⟨hnm.2.1⟩
      have hne : verb ≠ W8 112 ∧ verb ≠ W8 84 ∧ verb ≠ W8 119 := by
        rcases hok with rfl | rfl <;> decide
      have hne112 : W32 (uint.nat verb : Int) ≠ W32 112 := by intro h; apply hne.1; word
      have hne84 : W32 (uint.nat verb : Int) ≠ W32 84 := by intro h; apply hne.2.1; word
      have hsw := hnm.1
      simp only [SwitchType, not_or] at hsw
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hsw
      wp_method_call; wp_call
      iunfold isPrinter at Hp
      icases Hp with ⟨%x0, Hp⟩
      iunfold isPrinterA at Hp
      icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
      wp_auto
      rw [decide_eq_false hne84]
      wp_auto
      rw [decide_eq_false hne112]
      repeat' (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19, ↓reduceIte, decide_false])
      wp_apply (wp_handleMethods.2.1 p (interface.mkOk T #b) ⟨T, #b⟩ bs (vFlags plus) (W64 0)
        (W64 0) verb rfl hnm.2.2 rfl hne.2.2) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
      · unfold isPrinterA; iframe
      have hkb : go.kindOf go.bool = some 1 := by simp [go.kindOf, go.bool]
      have hdi : reflect.directIfaceN 1 T = some false :=
        reflect.directIfaceN_of_kind (t := T) (u := go.bool) 0 hkb (by omega) (by omega)
      wp_apply (wp_ValueOf.2.1 (V := Bool) (t := T) (u := go.bool) 1 1 b hkb hdi rfl) as %q Hq
      try wp_auto
      wp_apply (wp_printValue.1 (T := T) p q (DFrac.own 1) b _ bs plus (W64 0) (W64 0) verb
        ⟨rfl, by dsimp only; exact (by decide : (W64 (1 : Nat) ||| W64 128) &&& W64 31 = W64 1)⟩ hok) $$ [Hp Hq] as ⟨Hp, -⟩
      · iframe Hq; unfold isPrinter; iexists _; iexact Hp
      iapply HΦ
      iexists _
      isplitr
      · ipureintro; rcases hok with rfl | rfl; exact hout _ (by simp) (DirOut.bool_v b); exact hout _ (by simp) (DirOut.bool_t b)
      isplitl [Hp]
      · unfold isPrinter; iexists _; iexact Hp
      simp only [isArg]; ipureintro; exact BoolArg.named T b hnm
  | int z =>
    have hio : md.IntOk verb := by cases md <;> exact hok
    iintro %Φ ⟨#Hpkg, Hp, Ha⟩ HΦ
    iunfold isArg at Ha
    icases Ha with %Ha
    cases Ha with
    | int n | int64 n | int32 n | int16 n | int8 n
    | uint n | uint64 n | uint32 n | uint16 n | uint8 n | uintptr n =>
      have hfi := fun x v s => wp_fmtInteger p x bs md v s verb hio
      have hv4 : verb = verb_d ∨ verb = verb_v ∨ verb = verb_x ∨ verb = verb_X := by
        cases md with
        | width zw => rcases hio.1 with h | h | h <;> simp [h]
        | plusV => exact Or.inr (Or.inl hio)
        | prec pr => exact hio.1
      rcases hv4 with rfl | rfl | rfl | rfl <;>
      · first
          | rw [show (W32 (uint.nat verb_d : Int) : w32) = W32 100 from rfl] at hfi ⊢
          | rw [show (W32 (uint.nat verb_v : Int) : w32) = W32 118 from rfl] at hfi ⊢
          | rw [show (W32 (uint.nat verb_x : Int) : w32) = W32 120 from rfl] at hfi ⊢
          | rw [show (W32 (uint.nat verb_X : Int) : w32) = W32 88 from rfl] at hfi ⊢
        wp_method_call; wp_call
        iunfold isPrinter at Hp
        icases Hp with ⟨%x0, Hp⟩
        iunfold isPrinterA at Hp
        icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
        wp_auto
        simp only [signed, unsigned]
        wp_apply (hfi _ _ _) $$ [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
        · unfold isPrinterA; iframe
        iapply HΦ
        iexists _
        isplitr
        · ipureintro
          exact fmt.Mod.Out_int _ hio
        isplitl [Hp]
        · unfold isPrinter; iexists _
          iExactEq Hp
          try simp only [fmt.sint_Z_W64_sint_Z_w8, fmt.sint_Z_W64_sint_Z_w16,
            fmt.sint_Z_W64_sint_Z_w32, fmt.uint_Z_W64_uint_Z_w8, fmt.uint_Z_W64_uint_Z_w16,
            fmt.uint_Z_W64_uint_Z_w32]
          rfl
        simp only [isArg]
        ipureintro
        constructor!
    | @named_int T hTu n hnm =>
      haveI : go.NotInterface go.int64 := ⟨by simp [go.int64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.int := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_signed hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w64) (T := T) (u := go.int) 2 n n hnm
        (by simp [go.kindOf, go.bool, go.int]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      iframe; simp only [isArg]; ipureintro; exact IntArg.named_int T n hnm
    | @named_int64 T hTu n hnm =>
      haveI : go.NotInterface go.int64 := ⟨by simp [go.int64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.int64 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_signed hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w64) (T := T) (u := go.int64) 6 n n hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      iframe; simp only [isArg]; ipureintro; exact IntArg.named_int64 T n hnm
    | @named_int32 T hTu n hnm =>
      haveI : go.NotInterface go.int64 := ⟨by simp [go.int64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.int32 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_signed hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w32) (T := T) (u := go.int32) 5 n (W64 (sint.Z n)) hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      isplitl [Hp]
      · iExactEq Hp; rw [fmt.sint_Z_W64_sint_Z_w32]
      simp only [isArg]; ipureintro; exact IntArg.named_int32 T n hnm
    | @named_int16 T hTu n hnm =>
      haveI : go.NotInterface go.int64 := ⟨by simp [go.int64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.int16 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_signed hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w16) (T := T) (u := go.int16) 4 n (W64 (sint.Z n)) hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      isplitl [Hp]
      · iExactEq Hp; rw [fmt.sint_Z_W64_sint_Z_w16]
      simp only [isArg]; ipureintro; exact IntArg.named_int16 T n hnm
    | @named_int8 T hTu n hnm =>
      haveI : go.NotInterface go.int64 := ⟨by simp [go.int64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.int8 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_signed hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w8) (T := T) (u := go.int8) 3 n (W64 (sint.Z n)) hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      isplitl [Hp]
      · iExactEq Hp; rw [fmt.sint_Z_W64_sint_Z_w8]
      simp only [isArg]; ipureintro; exact IntArg.named_int8 T n hnm
    | @named_uint T hTu n hnm =>
      haveI : go.NotInterface go.uint64 := ⟨by simp [go.uint64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.uint := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_unsigned hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w64) (T := T) (u := go.uint) 7 n n hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      iframe; simp only [isArg]; ipureintro; exact IntArg.named_uint T n hnm
    | @named_uint64 T hTu n hnm =>
      haveI : go.NotInterface go.uint64 := ⟨by simp [go.uint64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.uint64 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_unsigned hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w64) (T := T) (u := go.uint64) 11 n n hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64,
          go.uint, go.uint8, go.uint16, go.uint32, go.uint64]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      iframe; simp only [isArg]; ipureintro; exact IntArg.named_uint64 T n hnm
    | @named_uint32 T hTu n hnm =>
      haveI : go.NotInterface go.uint64 := ⟨by simp [go.uint64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.uint32 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_unsigned hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w32) (T := T) (u := go.uint32) 10 n (W64 (uint.Z n)) hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64,
          go.uint, go.uint8, go.uint16, go.uint32]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      isplitl [Hp]
      · iExactEq Hp; rw [fmt.uint_Z_W64_uint_Z_w32]
      simp only [isArg]; ipureintro; exact IntArg.named_uint32 T n hnm
    | @named_uint16 T hTu n hnm =>
      haveI : go.NotInterface go.uint64 := ⟨by simp [go.uint64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.uint16 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_unsigned hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w16) (T := T) (u := go.uint16) 9 n (W64 (uint.Z n)) hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64,
          go.uint, go.uint8, go.uint16]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      isplitl [Hp]
      · iExactEq Hp; rw [fmt.uint_Z_W64_uint_Z_w16]
      simp only [isArg]; ipureintro; exact IntArg.named_uint16 T n hnm
    | @named_uint8 T hTu n hnm =>
      haveI : go.NotInterface go.uint64 := ⟨by simp [go.uint64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.uint8 := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_unsigned hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w8) (T := T) (u := go.uint8) 8 n (W64 (uint.Z n)) hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64,
          go.uint, go.uint8]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      isplitl [Hp]
      · iExactEq Hp; rw [fmt.uint_Z_W64_uint_Z_w8]
      simp only [isArg]; ipureintro; exact IntArg.named_uint8 T n hnm
    | @named_uintptr T hTu n hnm =>
      haveI : go.NotInterface go.uint64 := ⟨by simp [go.uint64]⟩
      have heT : go.convertExposed T = false := by
        have hT : _root_.Perennial.underlying T = go.uintptr := go.is_underlying
        simp only [go.convertExposed, hT, hnm.2.1]; rfl
      wp_apply (wp_printArg_named_unsigned hz64 hz128 wp_handleMethods wp_ValueOf wp_printValue
        (V := w64) (T := T) (u := go.uintptr) 12 n n hnm
        (by simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64,
          go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr]) (by decide)
        (by omega) (by omega) rfl (by decide) rfl rfl heT p bs md verb hio) $$ [$Hp] as Hp
      iapply HΦ; iexists _; isplitr
      · ipureintro; exact fmt.Mod.Out_int _ hio
      iframe; simp only [isArg]; ipureintro; exact IntArg.named_uintptr T n hnm
  | str t =>
    obtain ⟨plus, hmf, hmw, hmp, hok, hplus, hout, htree⟩ := Mod.ok_simple hok (by simp)
    simp only [DirOk] at hok
    rw [hmf, hmw, hmp]
    have hverb : verb = verb_s ∨ verb = verb_v ∨ verb = verb_x ∨ verb = verb_q := by
      rcases hok with h | h | ⟨h, _⟩ | h <;> simp [h]
    have hlen : verb = verb_x → t.length < 2 ^ 62 := by
      rintro rfl
      rcases hok with h | h | ⟨_, hl⟩ | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact hl
      · exact absurd h (by decide)
    have hverb' := hverb
    iintro %Φ ⟨#Hpkg, Hp, Ha⟩ HΦ
    iunfold isArg at Ha
    icases Ha with %Ha
    cases Ha with
    | str =>
      have hfs := wp_fmtString p (interface.mkOk go.string #t) bs plus (W64 0) (W64 0) t verb hverb hlen
      rcases hverb with rfl | rfl | rfl | rfl <;>
      · first
          | rw [show (W32 (uint.nat verb_s : Int) : w32) = W32 115 from rfl] at hfs ⊢
          | rw [show (W32 (uint.nat verb_v : Int) : w32) = W32 118 from rfl] at hfs ⊢
          | rw [show (W32 (uint.nat verb_x : Int) : w32) = W32 120 from rfl] at hfs ⊢
          | rw [show (W32 (uint.nat verb_q : Int) : w32) = W32 113 from rfl] at hfs ⊢
        wp_method_call; wp_call
        iunfold isPrinter at Hp
        icases Hp with ⟨%x0, Hp⟩
        iunfold isPrinterA at Hp
        icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
        wp_auto
        wp_apply hfs $$ [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as ⟨%o, %Ho, Hp⟩
        · unfold isPrinterA; iframe
        iapply HΦ
        iexists o
        isplitr
        · ipureintro; exact hout _ (by simp) (Ho.dirOut_str hverb')
        isplitl [Hp]
        · unfold isPrinter; iexists _; iexact Hp
        simp only [isArg]; ipureintro; exact StrArg.str t
    | @named T hTu _ hnm =>
      haveI : go.NotLayoutModelled T := ⟨hnm.2.1⟩
      have hne : verb ≠ W8 112 ∧ verb ≠ W8 84 ∧ verb ≠ W8 119 := by
        rcases hverb with rfl | rfl | rfl | rfl <;> decide
      have hne112 : W32 (uint.nat verb : Int) ≠ W32 112 := by intro h; apply hne.1; word
      have hne84 : W32 (uint.nat verb : Int) ≠ W32 84 := by intro h; apply hne.2.1; word
      have hsw := hnm.1
      simp only [SwitchType, not_or] at hsw
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hsw
      wp_method_call; wp_call
      iunfold isPrinter at Hp
      icases Hp with ⟨%x0, Hp⟩
      iunfold isPrinterA at Hp
      icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
      wp_auto
      rw [decide_eq_false hne84]
      wp_auto
      rw [decide_eq_false hne112]
      repeat' (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19, ↓reduceIte, decide_false])
      wp_apply (wp_handleMethods.2.1 p (interface.mkOk T #t) ⟨T, #t⟩ bs (vFlags plus) (W64 0)
        (W64 0) verb rfl hnm.2.2 rfl hne.2.2) $$
        [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
      · unfold isPrinterA; iframe
      have hks : go.kindOf go.string = some 24 := by
        simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64,
          go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr,
          go.float32, go.float64, go.complex64, go.complex128, go.string]
      have hdi : reflect.directIfaceN 1 T = some false :=
        reflect.directIfaceN_of_kind (t := T) (u := go.string) 0 hks (by omega) (by omega)
      wp_apply (wp_ValueOf.2.1 (V := GoString) (t := T) (u := go.string) 24 1 t hks hdi rfl) as %q Hq
      try wp_auto
      wp_apply (wp_printValue.2.2.2.1 (T := T) p q (DFrac.own 1) t _ bs plus (W64 0) (W64 0) verb
        ⟨rfl, by dsimp only; exact (by decide : (W64 (24 : Nat) ||| W64 128) &&& W64 31 = W64 24)⟩ hverb hlen) $$ [Hp Hq] as ⟨%o, %Ho, Hp, -⟩
      · iframe Hq; unfold isPrinter; iexists _; iexact Hp
      iapply HΦ
      iexists o
      isplitr
      · ipureintro; exact hout _ (by simp) (Ho.dirOut_str hverb')
      isplitl [Hp]
      · unfold isPrinter; iexists _; iexact Hp
      simp only [isArg]; ipureintro; exact StrArg.named T t hnm
  | bytes ys dq =>
    obtain ⟨plus, hmf, hmw, hmp, hok, hplus, hout, htree⟩ := Mod.ok_simple hok (by simp)
    simp only [DirOk] at hok
    rw [hmf, hmw, hmp]
    obtain rfl := hplus _ _ rfl
    have hverb : verb = verb_s ∨ verb = verb_v ∨ verb = verb_d ∨ verb = verb_x := by
      rcases hok with h | h | h | ⟨h, _⟩ <;> simp [h]
    have hlen : verb = verb_x → ys.length < 2 ^ 62 := by
      rintro rfl
      rcases hok with h | h | h | ⟨_, hl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact hl
    have hfb := fun sl => wp_fmtBytes p arg bs (W64 0) (W64 0) sl ys dq verb go!"[]byte" hverb hlen
    rcases hverb with rfl | rfl | rfl | rfl <;>
    · first
        | rw [show (W32 (uint.nat verb_s : Int) : w32) = W32 115 from rfl] at hfb ⊢
        | rw [show (W32 (uint.nat verb_v : Int) : w32) = W32 118 from rfl] at hfb ⊢
        | rw [show (W32 (uint.nat verb_d : Int) : w32) = W32 100 from rfl] at hfb ⊢
        | rw [show (W32 (uint.nat verb_x : Int) : w32) = W32 120 from rfl] at hfb ⊢
      wp_start as ⟨Hp, Ha⟩
      iunfold isArg at Ha
      icases Ha with ⟨%sl, %Ha, Hsl⟩
      subst Ha
      iunfold isPrinter at Hp
      icases Hp with ⟨%x0, Hp⟩
      iunfold isPrinterA at Hp
      icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
      wp_auto
      wp_apply (hfb sl) $$ [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe $Hsl] as ⟨Hp, Hsl⟩
      · unfold isPrinterA; iframe
      iapply HΦ
      iexists _
      isplitr
      · ipureintro
        first
          | exact hout _ (by simp) (DirOut.bytes_s _ _)
          | exact hout _ (by simp) (DirOut.bytes_v _ _)
          | exact hout _ (by simp) (DirOut.bytes_d _ _)
          | exact hout _ (by simp) (DirOut.bytes_x _ _)
      isplitl [Hp]
      · unfold isPrinter; iexists _; iexact Hp
      simp only [isArg]
      iexists sl
      iframe
      itrivial
  | method P =>
    obtain ⟨plus, hmf, hmw, hmp, hok, hplus, hout, htree⟩ := Mod.ok_simple hok (by simp)
    simp only [DirOk] at hok
    rw [hmf, hmw, hmp]
    have hverb : verb = verb_s ∨ verb = verb_v ∨ verb = verb_x ∨ verb = verb_q := by
      rcases hok with h | h | ⟨h, _⟩ | h <;> simp [h]
    have hlen : verb = verb_x → ∀ s, P s → s.length < 2 ^ 62 := by
      rintro rfl
      rcases hok with h | h | ⟨_, hl⟩ | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact hl
      · exact absurd h (by decide)
    have hhm := fun ii m hx hm =>
      wp_handleMethods.1 p arg ii m P bs plus (W64 0) (W64 0) verb hx hm hverb hlen
    have hverb' := hverb
    rcases hverb with rfl | rfl | rfl | rfl <;>
    · first
        | rw [show (W32 (uint.nat verb_s : Int) : w32) = W32 115 from rfl] at hhm ⊢
        | rw [show (W32 (uint.nat verb_v : Int) : w32) = W32 118 from rfl] at hhm ⊢
        | rw [show (W32 (uint.nat verb_x : Int) : w32) = W32 120 from rfl] at hhm ⊢
        | rw [show (W32 (uint.nat verb_q : Int) : w32) = W32 113 from rfl] at hhm ⊢
      wp_start as ⟨Hp, Ha⟩
      iunfold isArg at Ha
      icases Ha with ⟨%ii, %m, ⟨%hx, %hm⟩, #Hm⟩
      subst hx
      have hsw := hm.1
      simp only [SwitchType, not_or] at hsw
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hsw
      iunfold isPrinter at Hp
      icases Hp with ⟨%x0, Hp⟩
      iunfold isPrinterA at Hp
      icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
      repeat' (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19, ↓reduceIte, decide_false])
      wp_apply (hhm ii m rfl hm) $$ [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as ⟨%s, %o, ⟨%Hs, %Ho⟩, Hp⟩
      · unfold isPrinterA; iframe; iexact Hm
      iapply HΦ
      iexists o
      isplitr
      · ipureintro
        exact hout _ (by simp) (Ho.dirOut_method Hs hverb')
      isplitl [Hp]
      · unfold isPrinter; iexists _; iexact Hp
      simp only [isArg]
      iexists ii, m
      isplitr
      · ipureintro; exact ⟨rfl, hm⟩
      iexact Hm

/-- `printArg`'s spec, with the semantics' rules for `complex64` and `complex128` (their
underlying types and zero values, `Complex64Semantics`/`Complex128Semantics`). -/
theorem fmt.pp.printArg.wp_proof
    (wp_fmtBool : fmt.pp.fmtBool.spec (GF := GF) (hG := hG))
    (wp_fmtInteger : fmt.pp.fmtInteger.spec (GF := GF) (hG := hG))
    (wp_fmtString : fmt.pp.fmtString.spec (GF := GF) (hG := hG))
    (wp_fmtBytes : fmt.pp.fmtBytes.spec (GF := GF) (hG := hG))
    (wp_handleMethods : fmt.pp.handleMethods.spec (GF := GF) (hG := hG))
    (wp_printValue : fmt.pp.printValue.spec (GF := GF) (hG := hG))
    (wp_padString : fmt.fmt.padString.spec (GF := GF) (hG := hG))
    (wp_ValueOf : reflect.ValueOf.spec (GF := GF) (hG := hG)) :
    fmt.pp.printArg.spec (GF := GF) (hG := hG) :=
  fmt.pp.printArg.wp_proof_of_complex (z64 := #(_root_.Perennial.zero_val (w32 × w32)))
    (z128 := #(_root_.Perennial.zero_val (w64 × w64))) (by simp) (by simp) wp_fmtBool wp_fmtInteger
    wp_fmtString wp_fmtBytes wp_handleMethods wp_printValue wp_padString wp_ValueOf

end proof

end Perennial
