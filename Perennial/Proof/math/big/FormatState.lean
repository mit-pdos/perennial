/- The sign, digit case, precision and field width of Int.Format. -/
module

public import Perennial.Proof.math.big.TextOutput
public import Perennial.Spec.math.big.writeMultiple
public import Perennial.Spec.fmt.Fprint
public import Perennial.Spec.fmt.Fprintf

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def outputBase (ch : w32) : Option w64 :=
  if ch = W32 98 then some (W64 2)
  else if ch = W32 111 ∨ ch = W32 79 then some (W64 8)
  else if ch = W32 100 ∨ ch = W32 115 ∨ ch = W32 118 then some (W64 10)
  else if ch = W32 120 ∨ ch = W32 88 then some (W64 16)
  else none

structure FormatOptions where
  flag : w64 → Bool
  precision : w64
  precisionSet : Bool
  width : w64
  widthSet : Bool

def outputSign (opt : FormatOptions) (x : Int) : GoString :=
  if x < 0 then go!"-" else if opt.flag (W64 43) then go!"+"
  else if opt.flag (W64 32) then go!" " else []

def outputPrefix (opt : FormatOptions) (ch : w32) : GoString :=
  if ch = W32 79 then go!"0o"
  else if opt.flag (W64 35) then
    if ch = W32 98 then go!"0b"
    else if ch = W32 111 then go!"0"
    else if ch = W32 120 then go!"0x"
    else if ch = W32 88 then go!"0X" else []
  else []

def upperDigit (d : w8) : w8 :=
  if uint.Z (W8 97) ≤ uint.Z d ∧ uint.Z d ≤ uint.Z (W8 122)
  then W8 65 + (d - W8 97) else d

def outputDigits (ch : w32) (ds : GoString) : GoString :=
  if ch = W32 88 then ds.map upperDigit else ds

def omitDigits (opt : FormatOptions) (ds : GoString) : Prop :=
  opt.precisionSet = true ∧ opt.precision = W64 0 ∧ ds = go!"0"

instance (opt : FormatOptions) (ds : GoString) : Decidable (omitDigits opt ds) := by
  unfold omitDigits; infer_instance

def precisionZeros (opt : FormatOptions) (ds : GoString) : w64 :=
  if opt.precisionSet = true ∧ sint.Z (W64 ds.length) < sint.Z opt.precision
  then opt.precision - W64 ds.length else W64 0

structure Padding where
  left : w64
  zeros : w64
  right : w64

def outputPadding (opt : FormatOptions) (sign pre ds : GoString) : Padding :=
  let zeros := precisionZeros opt ds
  let length := W64 sign.length + W64 pre.length + zeros + W64 ds.length
  if opt.widthSet = true ∧ sint.Z length < sint.Z opt.width then
    let d := opt.width - length
    if opt.flag (W64 45) then ⟨W64 0,zeros,d⟩
    else if opt.flag (W64 48) = true ∧ opt.precisionSet = false then ⟨W64 0,d,W64 0⟩
    else ⟨d,zeros,W64 0⟩
  else ⟨W64 0,zeros,W64 0⟩

def fieldBytes (opt : FormatOptions) (sign pre ds : GoString) : GoString :=
  let pad := outputPadding opt sign pre ds
  (List.replicate (sint.nat pad.left) go!" ").flatten ++ sign ++ pre ++
  (List.replicate (sint.nat pad.zeros) go!"0").flatten ++ ds ++
  (List.replicate (sint.nat pad.right) go!" ").flatten

def formatted (opt : FormatOptions) (ch : w32) (base : w64) (x : Int) : GoString :=
  let ds := outputDigits ch (radixMagnitude (sint.nat base) x.natAbs)
  if omitDigits opt ds then [] else fieldBytes opt (outputSign opt x) (outputPrefix opt ch) ds

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

structure FormatSession (r : GoInterfaceOk) (S : GoString → IProp GF) (opt : FormatOptions) : Prop where
  write : formatWriter (hG := hG) r S
  flag : ∀ c : w64, {{ (True : IProp GF) }}
    (App (Val #(methods r.ty go!"Flag" r.v)) (Val #c)) {{ RET #(opt.flag c); True }}
  precision : {{ (True : IProp GF) }}
    (App (Val #(methods r.ty go!"Precision" r.v)) (Val #()))
    {{ RET (PairV #opt.precision #opt.precisionSet); True }}
  width : {{ (True : IProp GF) }}
    (App (Val #(methods r.ty go!"Width" r.v)) (Val #()))
    {{ RET (PairV #opt.width #opt.widthSet); True }}

theorem formatWriter.lend {r : GoInterfaceOk} {S : GoString → IProp GF}
    (writer : formatWriter (hG := hG) r S) (out : GoString) :
    ⊢ fmt.writeSpec (GF := GF) r (S out) (fun s _ _ => S (out ++ s)) := by
  unfold fmt.writeSpec
  iintro %sl %s %Φ HP Hsl HΦ
  iapply writer out sl s $$ [$HP $Hsl]
  inext
  iintro %n %err ⟨HP,Hsl⟩
  iapply HΦ $$ %n %err Hsl HP

variable [package_sem : math.big.Assumptions]

theorem wp_unsignedText
    (s : GoSlice) (ws : List w64) (dq : DFrac) (base : w64)
    (itoa : magnitudeTextAt (GF := GF) (hG := hG) (natValue ws).natAbs base)
    (norm : natNormalized ws) (lo : 2 ≤ sint.Z base) (hi : sint.Z base ≤ 62) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ s ↦*{dq} ws }}
      (App (Val (s @!! nat.ty @!! go!"utoa")) (Val #base))
    {{ (b : GoSlice), RET #b; s ↦*{dq} ws ∗
        b ↦* radixMagnitude (sint.nat base) (natValue ws).natAbs ∗ ownSliceCap w8 b (DFrac.own 1) }} := by
  wp_start as Hs
  wp_auto
  wp_method_call
  wp_auto
  wp_apply itoa s ws dq false rfl norm lo hi $$ [$Hs] as %b ⟨Hs,Hb,Hc⟩
  simp only [↓reduceIte,radixText,Int.not_lt.mpr (natValue_nonneg ws),List.nil_append]
  iapply HΦ; iframe

def upperPrefix (ds : List w8) (i : Nat) : List w8 :=
  (ds.take i).map upperDigit ++ ds.drop i

theorem upperPrefix_step (ds : List w8) (i : Nat) (lt : i < ds.length) :
    (upperPrefix ds i)[i]? = some ds[i] ∧
    (upperPrefix ds i).set i (upperDigit ds[i]) = upperPrefix ds (i+1) := by
  have eq : ((ds.take i).map upperDigit).length = i := by simp; omega
  unfold upperPrefix
  rw [List.drop_eq_getElem_cons lt,List.take_add_one,List.getElem?_eq_getElem lt]
  rw [List.getElem?_append_right (by omega),List.set_append_right _ _ (by omega),eq,Nat.sub_self]
  rw [List.map_append,List.append_assoc]; exact ⟨rfl,rfl⟩

end Perennial.math.big
