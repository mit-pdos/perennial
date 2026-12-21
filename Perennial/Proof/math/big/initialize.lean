/-
The proof of `math/big.initialize'`.
-/
module

public import Perennial.Spec.math.big.initialize
public import Perennial.Spec.math.initialize
public import Perennial.Spec.fmt.initialize
public import Perennial.Spec.sync.initialize
public import Perennial.Spec.slices.initialize
public import Perennial.Spec.errors.initialize
public import Perennial.Spec.strings.initialize
public import Perennial.Spec.bytes.initialize
public import Perennial.Spec.math.rand.initialize
public import Perennial.Spec.math.bits.initialize
public import Perennial.Spec.internal.byteorder.initialize
public import Perennial.Spec.errors.New

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 2000000 in
theorem math.big.initialize'.wp_proof
    (wp_sync_initialize : sync.initialize'.spec (GF := GF) (hG := hG))
    (wp_slices_initialize : slices.initialize'.spec (GF := GF) (hG := hG))
    (wp_math_initialize : math.initialize'.spec (GF := GF) (hG := hG))
    (wp_fmt_initialize : fmt.initialize'.spec (GF := GF) (hG := hG))
    (wp_errors_initialize : errors.initialize'.spec (GF := GF) (hG := hG))
    (wp_strings_initialize : strings.initialize'.spec (GF := GF) (hG := hG))
    (wp_bytes_initialize : bytes.initialize'.spec (GF := GF) (hG := hG))
    (wp_rand_initialize : math.rand.initialize'.spec (GF := GF) (hG := hG))
    (wp_byteorder_initialize : internal.byteorder.initialize'.spec (GF := GF) (hG := hG))
    (wp_bits_initialize : math.bits.initialize'.spec (GF := GF) (hG := hG))
    (wp_New : errors.New.spec (GF := GF) (hG := hG)) :
    math.big.initialize'.spec (GF := GF) (hG := hG) := fun get_is_pkg_init Hinit => by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  repeat (first
    | wp_apply wp_GlobalAlloc (V := GoArray w8 _) _ (go.ArrayType _ go.uint8) as _
    | wp_apply wp_GlobalAlloc (V := GoArray w64 _) _ (go.ArrayType _ go.uint64) as _
    | wp_apply wp_GlobalAlloc (V := sync.Pool) stackPool sync.Pool.ty as Hpool
    | wp_apply wp_GlobalAlloc (V := Loc) intOne (go.PointerType _) as HintOne
    | wp_apply wp_GlobalAlloc (V := Loc) _ (go.PointerType _) as _
    | wp_apply wp_GlobalAlloc (V := GoSlice) natOne nat.ty as Hone
    | wp_apply wp_GlobalAlloc (V := GoSlice) natTwo nat.ty as Htwo
    | wp_apply wp_GlobalAlloc (V := GoSlice) _ nat.ty as _
    | wp_apply wp_GlobalAlloc (V := math.big.«struct#e2440350») cacheBase10 «struct#e2440350».underlying as Hcache
    | wp_apply wp_GlobalAlloc (V := GoInterface) errNoDigits go.error as Hno
    | wp_apply wp_GlobalAlloc (V := GoInterface) errInvalSep go.error as Hsep
    | wp_apply wp_GlobalAlloc (V := GoInterface) _ go.error as _
    | wp_apply wp_GlobalAlloc (V := w64) basicSqrThreshold go.int as Hbasic
    | wp_apply wp_GlobalAlloc (V := w64) karatsubaThreshold go.int as Hmul
    | wp_apply wp_GlobalAlloc (V := w64) karatsubaSqrThreshold go.int as Hsqr
    | wp_apply wp_GlobalAlloc (V := w64) divRecursiveThreshold go.int as Hdiv
    | wp_apply wp_GlobalAlloc (V := w64) leafSize go.int as Hleaf
    | wp_apply wp_GlobalAlloc (V := w64) _ go.int as _)
  wp_apply wp_sync_initialize _ Hinit.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  wp_apply wp_slices_initialize _ Hinit.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hslices⟩
  wp_apply wp_rand_initialize _ Hinit.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hrand⟩
  wp_apply wp_bytes_initialize _ Hinit.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hbytes⟩
  wp_apply wp_byteorder_initialize _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hbyteorder⟩
  wp_apply wp_errors_initialize _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Herrors⟩
  wp_apply wp_strings_initialize _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hstrings⟩
  wp_apply wp_math_initialize _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hmath⟩
  wp_apply wp_fmt_initialize _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hfmt⟩
  wp_apply wp_bits_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Hbits⟩
  -- The first word slice literal initializes natOne.
  iapply wp_fupd
  wp_apply wp_slice_literal (V := w64) [W64 1]
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hwords, -⟩
  repeat (first
    | (wp_apply wp_slice_literal (V := w64) [W64 2]
       isplitr
       · ipureintro; rfl
       iintro %two ⟨HwordsTwo, -⟩)
    | (wp_apply wp_slice_literal (V := w64) [_]
       isplitr
       · ipureintro; rfl
       iintro %_ ⟨_, _⟩)
    | wp_call
    | wp_auto)
  wp_apply wp_New as %eno ⟨%hno,-⟩
  wp_apply wp_New as %esep ⟨%hsep,-⟩
  repeat (first | wp_call | wp_auto)
  imod sync.init_Pool (globalAddr stackPool) (zero_val sync.Pool) iprop(True) stackElem ⊤ rfl
    $$ [Hpool] with #Hstack
  · iframe Hpool
    unfold sync.newSpec
    ileft
    ipureintro
    rfl
  iStructNamed Hcache
  have hz : (zero_val (GoArray divisor 64)).arr = List.replicate 64 (zero_val divisor) := rfl
  ihave Htab := slice_array _ 64 (zero_val (GoArray divisor 64)) (by rw [hz,List.length_replicate]; decide) $$ table
  rw [hz]
  icases (ownSlice_split_all (W64 0) (decimalTable (sem := sem)) (DFrac.own 1) (List.replicate 64 (zero_val divisor))
    ⟨by decide,show sint.Z (W64 0) ≤ sint.Z (W64 64) by decide⟩).1 $$ Htab with ⟨Hstart,Hend⟩
  simp only [show sint.nat (W64 0) = 0 from rfl,List.take_zero,List.drop_zero]
  ipersist Hstart
  imod sync.init_Mutex decimalCache ⊤ _ $$ Mutex [Hend] with #Hcache
  · inext
    unfold decimalCache
    iexists ([] : List divisor)
    isplit; · ipureintro; exact Nat.zero_le _
    unfold conversionTable
    simp only [List.length_nil,Nat.sub_zero,Int.natCast_zero]
    isplitr [Hend]
    · isplit; · iexact Hstart
      imodintro; iintro %i %d %get; simp at get
    iexact Hend
  ipersist Hleaf
  ipersist Hbasic
  ipersist Hmul
  ipersist Hsqr
  ipersist Hdiv
  ipersist Htwo
  ipersist HwordsTwo
  ipersist Hno
  ipersist Hsep
  ipersist Hone
  ipersist HintOne
  ipersist «$r0»
  ipersist Hwords
  imodintro
  iframe Hown
  is_pkg_init_finish
  isplitr
  · itrivial
  imodintro
  imodintro
  isplitl
  · isplitl
    · iexists _, _
      iframe Hone Hwords HintOne «$r0»
    unfold thresholds
    iframe Hstack Hbasic Hmul Hsqr Hdiv
  iexists _,eno,esep
  iframe Htwo HwordsTwo Hno Hsep Hleaf Hcache
  ipureintro; exact ⟨hno,hsep⟩

end proof

end Perennial
