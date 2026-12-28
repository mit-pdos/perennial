/-
What `%v` and `%+v` write for a value that `fmt` prints by reflection (`printValue`): the vocabulary
of the specs of structs, slices, interfaces and maps.

* `Tree`: a printable value as a tree (booleans, integers, strings, values with a `String` or `Error`
  method, interfaces, structs, slices, maps, and a pointer to one of the last three at the top), and
  `Tree.textV plus`, what `%v` (`plus = false`: `Tree.text`) or `%+v` writes for it.
* `Tree.At n t`: `printValue` prints `t` so at depth `n`.
* `HoldsTree ro T X t R`: the value `X` of the Go type `T` is the tree `t`. `R` is what the
  printing reads besides the variable that holds `X`: the contents of the maps and slices in it.
-/
module

public import Perennial.Proof.fmt.Base
public import Perennial.Proof.reflect.HoldsLemmas
public import Perennial.Proof.slices.SortBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace fmt

/-! ## Trees and their text -/

/-- A value `%v` and `%+v` print by reflection. -/
inductive Tree where
  | bool (b : Bool)
  | int (z : Int)
  | str (s : GoString)
  /-- A nil interface. -/
  | nil
  /-- An interface that holds a value. -/
  | iface (t : Tree)
  /-- A value whose `Error` or `String` method returns `s`. -/
  | meth (s : GoString)
  /-- A struct: the name and the value of each field. -/
  | struct (fs : List (GoString × Tree))
  /-- A slice (nil or not), element by element. -/
  | slice (ts : List Tree)
  /-- A pointer to a struct, a slice or a map. -/
  | ptr (t : Tree)
  /-- A map (nil or not): its entries, in the order of the keys. -/
  | map (es : List (Tree × Tree))

/-- The strings `xs`, separated by spaces. -/
def spaced : List GoString → GoString
  | [] => []
  | [x] => x
  | x :: y :: xs => x ++ W8 32 :: spaced (y :: xs)

mutual

/-- What `%v`, or `%+v` if `plus`, writes for a tree: `{a b c}` for a struct, with `%+v`
`{A:a B:b C:c}`; `[a b c]` for a slice, `map[k:v k:v]` for a map, `<nil>` for a nil interface, what
an interface holds for another, and `&` before what a pointer points to. -/
def Tree.textV (plus : Bool) : Tree → GoString
  | .bool b => if b then go!"true" else go!"false"
  | .int z => decimalPad 0 z
  | .str s => s
  | .nil => go!"<nil>"
  | .iface t => t.textV plus
  | .meth s => s
  | .struct fs => W8 123 :: (spaced (Tree.fieldTexts plus fs) ++ [W8 125])
  | .slice ts => W8 91 :: (spaced (Tree.texts plus ts) ++ [W8 93])
  | .ptr t => W8 38 :: t.textV plus
  | .map es => go!"map[" ++ (spaced (Tree.entryTexts plus es) ++ [W8 93])

/-- The texts of the elements of a slice. -/
def Tree.texts (plus : Bool) : List Tree → List GoString
  | [] => []
  | t :: ts => t.textV plus :: Tree.texts plus ts

/-- The texts of the fields of a struct: `v`, or `Name:v` if `plus`. -/
def Tree.fieldTexts (plus : Bool) : List (GoString × Tree) → List GoString
  | [] => []
  | (n, t) :: fs => ((if plus then n ++ [W8 58] else []) ++ t.textV plus) :: Tree.fieldTexts plus fs

/-- `k:v` for each entry of a map. -/
def Tree.entryTexts (plus : Bool) : List (Tree × Tree) → List GoString
  | [] => []
  | (k, v) :: es => (k.textV plus ++ W8 58 :: v.textV plus) :: Tree.entryTexts plus es

end

/-- What `%v` writes for a tree. -/
abbrev Tree.text (t : Tree) : GoString := t.textV false

theorem Tree.texts_eq (plus : Bool) (ts : List Tree) :
    Tree.texts plus ts = ts.map (Tree.textV plus) := by
  induction ts with
  | nil => simp [Tree.texts]
  | cons t ts ih => simp [Tree.texts, ih]

theorem Tree.fieldTexts_eq (plus : Bool) (fs : List (GoString × Tree)) :
    Tree.fieldTexts plus fs =
      fs.map fun f => (if plus then f.1 ++ [W8 58] else []) ++ f.2.textV plus := by
  induction fs with
  | nil => simp [Tree.fieldTexts]
  | cons f fs ih => obtain ⟨n, t⟩ := f; simp [Tree.fieldTexts, ih]

theorem Tree.entryTexts_eq (plus : Bool) (es : List (Tree × Tree)) :
    Tree.entryTexts plus es = es.map fun e => e.1.textV plus ++ W8 58 :: e.2.textV plus := by
  induction es with
  | nil => simp [Tree.entryTexts]
  | cons e es ih => obtain ⟨k, v⟩ := e; simp [Tree.entryTexts, ih]

/-- What a pointer is printed as `&` and its target for. -/
def Tree.isComposite : Tree → Bool
  | .struct _ | .slice _ | .map _ => true
  | _ => false

/-- `t` is a pointer. -/
def Tree.isPtr : Tree → Bool
  | .ptr _ => true
  | _ => false

mutual

/-- `printValue` at depth `n` writes `t.textV`: it calls methods below the top only (at the top,
`printArg` has called them), and follows a pointer at the top only. (`depth` is an `int`: at 2^63 it
would be negative.) -/
def Tree.At : Nat → Tree → Prop
  | n, .meth _ => 0 < n ∧ n < 2 ^ 63
  | n, .ptr t => n = 0 ∧ t.isComposite = true ∧ t.At 1
  | n, .iface t => t.At (n + 1)
  | n, .struct fs => Tree.AtFields (n + 1) fs
  | n, .slice ts => Tree.AtAll (n + 1) ts
  | n, .map es => Tree.AtEntries (n + 1) es
  | _, _ => True

/-- `Tree.At` of the elements of a slice. -/
def Tree.AtAll : Nat → List Tree → Prop
  | _, [] => True
  | n, t :: ts => t.At n ∧ Tree.AtAll n ts

/-- `Tree.At` of the fields of a struct. -/
def Tree.AtFields : Nat → List (GoString × Tree) → Prop
  | _, [] => True
  | n, (_, t) :: fs => t.At n ∧ Tree.AtFields n fs

/-- `Tree.At` of the keys and elements of a map. -/
def Tree.AtEntries : Nat → List (Tree × Tree) → Prop
  | _, [] => True
  | n, (k, v) :: es => k.At n ∧ v.At n ∧ Tree.AtEntries n es

end

theorem Tree.AtAll_iff (n : Nat) (ts : List Tree) : Tree.AtAll n ts ↔ ∀ t ∈ ts, t.At n := by
  induction ts with
  | nil => simp [Tree.AtAll]
  | cons t ts ih => simp [Tree.AtAll, ih]

theorem Tree.AtFields_iff (n : Nat) (fs : List (GoString × Tree)) :
    Tree.AtFields n fs ↔ ∀ f ∈ fs, f.2.At n := by
  induction fs with
  | nil => simp [Tree.AtFields]
  | cons f fs ih => obtain ⟨m, t⟩ := f; simp [Tree.AtFields, ih]

theorem Tree.AtEntries_iff (n : Nat) (es : List (Tree × Tree)) :
    Tree.AtEntries n es ↔ ∀ e ∈ es, e.1.At n ∧ e.2.At n := by
  induction es with
  | nil => simp [Tree.AtEntries]
  | cons e es ih => obtain ⟨k, v⟩ := e; simp [Tree.AtEntries, ih, and_assoc]

/-! ## Read-only bits -/

/-- The read-only bits (`flag & 96`) of the `Value` of the field `fd` of a struct whose `Value` has
the read-only bits `ro`, as Go's `Value.Field` sets them (`reflect.fieldFlag`; `ex`: whether the
field is exported). -/
def fieldRo (ro : w64) (fd : go.field_decl) (ex : Bool) : w64 :=
  ro &&& W64 32 ||| (if ex then W64 0 else if go.isEmbeddedField fd then W64 64 else W64 32)

/-! ## Which Go values the trees are -/

section types
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- The types `printArg`'s type switch formats itself (before trying methods or reflection). -/
def SwitchType (t : go.GoType) : Prop :=
  t = go.bool ∨ t = go.float32 ∨ t = go.float64 ∨ t = go.complex64 ∨ t = go.complex128 ∨
  t = go.int ∨ t = go.int8 ∨ t = go.int16 ∨ t = go.int32 ∨ t = go.int64 ∨
  t = go.uint ∨ t = go.uint8 ∨ t = go.uint16 ∨ t = go.uint32 ∨ t = go.uint64 ∨ t = go.uintptr ∨
  t = go.string ∨ t = go.GoType.SliceType go.byte ∨ t = reflect.Value.ty

/-- `T` implements none of `Formatter`, `error` and `Stringer`, whose methods `handleMethods` calls
for `%v`. -/
def NoFormatMethods (T : go.GoType) : Prop :=
  go.typeSetContains T Formatter.ty = false ∧
  go.typeSetContains T go.error = false ∧
  go.typeSetContains T Stringer.ty = false

/-- `fmt` calls no method of a value of type `T` whose `Value` has the read-only bits `ro`: it may
not be read out of the `Value` (it is below an unexported field), or it has no formatting method. -/
def Quiet (ro : w64) (T : go.GoType) : Prop := ro = W64 0 → NoFormatMethods T

/-- `MethodArg ii m`: Go formats `ii` under `%s`, `%v` or `%x` by calling its method `m`
(`handleMethods`): its type is not one the type switch formats itself, it is not a `Formatter`,
and `m` is `Error` if it is an `error`, otherwise `String`, of a `Stringer`. -/
def MethodArg (ii : GoInterfaceOk) (m : GoString) : Prop :=
  ¬ SwitchType ii.ty ∧ go.typeSetContains ii.ty Formatter.ty = false ∧
  ((m = go!"Error" ∧ go.typeSetContains ii.ty go.error = true) ∨
   (m = go!"String" ∧ go.typeSetContains ii.ty go.error = false ∧
     go.typeSetContains ii.ty Stringer.ty = true))

end types

section vals
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The method `m` of `ii`, called with no arguments, returns some string `s` with `P s`, needing
nothing (persistently). -/
def methodSpec (ii : GoInterfaceOk) (m : GoString) (P : GoString → Prop) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ (∀ s : GoString, ⌜P s⌝ -∗ Φ #s) -∗
    WP (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ Φ }})

instance methodSpec_persistent (ii : GoInterfaceOk) (m : GoString) (P : GoString → Prop) :
    Persistent (methodSpec (GF := GF) ii m P) := by
  unfold methodSpec; infer_instance

/-- A value of the Go type `T`, with the Lean type that represents `T`. -/
structure GoVal (T : go.GoType) where
  V : Type
  [zeroVal : ZeroVal V]
  [typedPointsto : TypedPointsto (GF := GF) V]
  [intoValTyped : IntoValTyped (GF := GF) V T]
  x : V

attribute [instance] GoVal.zeroVal GoVal.typedPointsto

/-- A field of a struct: its declaration, whether it is exported, its value, the tree the value is,
and what the printing of it reads (`HoldsTree`). -/
structure FieldTree where
  decl : go.field_decl
  exported : Bool
  X : GoVal (GF := GF) (go.fieldDeclType decl)
  tree : Tree
  R : IProp GF

/-- An entry of a map: its key and element, the trees they are, and what the printing of the element
reads (`HoldsTree`; that of a key reads nothing more). -/
structure EntryTree (K V : Type) where
  key : K
  elem : V
  keyTree : Tree
  elemTree : Tree
  R : IProp GF

/-- An element of a slice: its value, the tree it is, and what the printing of it reads
(`HoldsTree`). -/
structure ElemTree (V : Type) where
  elem : V
  tree : Tree
  R : IProp GF

/-- `KeyOrder Kt lt`: the keys of type `Kt` (represented by `K`) are strings, booleans or integers,
which `fmtsort` orders by `lt`: strings bytewise, false before true, and integers by value. -/
inductive KeyOrder : (Kt : go.GoType) → {K : Type} → [ZeroVal K] → [TypedPointsto (GF := GF) K] →
    (lt : K → K → Prop) → Prop
  | str {Kt : go.GoType} [Kt ↓u go.string] [go.NotLayoutModelled Kt] :
      KeyOrder Kt go.GoStringLt
  | bool {Kt : go.GoType} [Kt ↓u go.bool] [go.NotLayoutModelled Kt] :
      KeyOrder Kt (fun x y : Bool => x = false ∧ y = true)
  | int {K : Type} [ZeroVal K] [TypedPointsto (GF := GF) K] {Kt u : go.GoType} [Kt ↓u u]
      [go.NotLayoutModelled Kt] [IntoValTyped (GF := GF) K Kt] (k : Nat) (f : K → w64)
      [∀ x : K, go.IsGoStepPureDet (Convert Kt go.int64) #x (Val #(f x))] :
      go.kindOf u = some k → 2 ≤ k → k ≤ 6 → (∀ x y, f x = f y → x = y) →
      KeyOrder Kt (fun x y : K => sint.Z (f x) < sint.Z (f y))
  | uint {K : Type} [ZeroVal K] [TypedPointsto (GF := GF) K] {Kt u : go.GoType} [Kt ↓u u]
      [go.NotLayoutModelled Kt] [IntoValTyped (GF := GF) K Kt] (k : Nat) (f : K → w64)
      [∀ x : K, go.IsGoStepPureDet (Convert Kt go.uint64) #x (Val #(f x))] :
      go.kindOf u = some k → 7 ≤ k → k ≤ 12 → (∀ x y, f x = f y → x = y) →
      KeyOrder Kt (fun x y : K => uint.Z (f x) < uint.Z (f y))

/-- `HoldsTree ro T X t R`: the value `X` of the Go type `T` is the printable value `t`. `ro` is the
read-only bits of the `reflect.Value` that holds it (0 for a value passed to `fmt`, and what
`Field` and `Elem` make of them below): where they are 0, `fmt` would call the type's formatting
methods, which it must not have (`Quiet`) but in the case `meth`. `R` holds the contents of the maps
and slices in `X`, and what a pointer points to, at any fractions, and the specs of the methods.

* a boolean, an integer or a string, of a predeclared or a defined type;
* a value whose type is an `error` or a `Stringer`, whose `Error` or `String` method returns the tree's
  string, and which may be read out;
* a nil interface, or an interface holding a printable value;
* a struct whose values an interface does not store in its data word (`directIfaceN`: one pointer-
  shaped field is such a word, on which the model of `Value.Field` is stuck), without blank fields
  and with ASCII field names, all exported unless the type is one of `go.privateFieldsSeen`: the points-to of the struct is that of its fields;
* a slice, possibly nil, that is not under an unexported field, element by element;
* a pointer to a struct, a slice or a map (`Tree.At`: printed so at the top only), not nil;
* a map, possibly nil, of at most `2^62` entries, with keys as in `KeyOrder`: the tree lists its
  entries in the order of the keys. -/
inductive HoldsTree : w64 → (T : go.GoType) → GoVal (GF := GF) T → Tree → IProp GF → Prop
  | bool {ro : w64} {T : go.GoType} [T ↓u go.bool] [go.NotLayoutModelled T] (b : Bool) :
      Quiet ro T → HoldsTree ro T ⟨Bool, b⟩ (.bool b) iprop(emp)
  | int {ro : w64} {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
      [go.NotLayoutModelled T] [IntoValTyped (GF := GF) V T] (k : Nat) (x : V) (y : w64)
      [go.IsGoStepPureDet (Convert T go.int64) #x (Val #y)] :
      go.kindOf u = some k → 2 ≤ k → k ≤ 6 → Quiet ro T →
      HoldsTree ro T ⟨V, x⟩ (.int (sint.Z y)) iprop(emp)
  | uint {ro : w64} {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
      [go.NotLayoutModelled T] [IntoValTyped (GF := GF) V T] (k : Nat) (x : V) (y : w64)
      [go.IsGoStepPureDet (Convert T go.uint64) #x (Val #y)] :
      go.kindOf u = some k → 7 ≤ k → k ≤ 12 → Quiet ro T →
      HoldsTree ro T ⟨V, x⟩ (.int (uint.Z y)) iprop(emp)
  | str {ro : w64} {T : go.GoType} [T ↓u go.string] [go.NotLayoutModelled T] (s : GoString) :
      Quiet ro T → HoldsTree ro T ⟨GoString, s⟩ (.str s) iprop(emp)
  | meth {T : go.GoType} [go.NotLayoutModelled T] (X : GoVal (GF := GF) T) (m s : GoString)
      (k n : Nat) (d : Bool) :
      go.kindOf (_root_.Perennial.underlying T) = some k → k ≠ 20 →
      reflect.directIfaceN n T = some d → MethodArg ⟨T, #X.x⟩ m →
      HoldsTree (W64 0) T X (.meth s) (methodSpec ⟨T, #X.x⟩ m (· = s))
  | nil {ro : w64} {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
      {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [go.NotLayoutModelled T]
      [IntoValTyped (GF := GF) Y T] (y : Y) :
      (#y : val) = #(interface.nil : GoInterface) → HoldsTree ro T ⟨Y, y⟩ .nil iprop(emp)
  | iface {ro : w64} {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
      {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [go.NotLayoutModelled T]
      [IntoValTyped (GF := GF) Y T] (y : Y) {T' : go.GoType} (X : GoVal (GF := GF) T') (t : Tree)
      (R : IProp GF) :
      (#y : val) = #(interface.mkOk T' #X.x) → go.isInterfaceType (_root_.Perennial.underlying T') = false →
      HoldsTree (reflect.flagRo ro) T' X t R →
      HoldsTree ro T ⟨Y, y⟩ (.iface t) R
  | struct {ro : w64} {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S : go.GoType}
      {fs : List go.field_decl} [S ↓u go.StructType fs] [IntoValTyped (GF := GF) V S]
      [TypeRepr (go.StructType fs) V] (x : V) (n : Nat) (l : List (FieldTree (GF := GF))) :
      Quiet ro S → fs = l.map (·.decl) → fs.length < 2 ^ 63 →
      reflect.directIfaceN n S = some false →
      (∀ (q : Loc) (dq : DFrac), (q ↦{dq} x : IProp GF) ⊣⊢ ⌜q ≠ null⌝ ∗
        [∗list] f ∈ l, structFieldRef V (go.fieldDeclName f.decl) q ↦{dq} f.X.x) →
      (∀ f ∈ l, go.isBlankField (go.fieldDeclName f.decl) = false ∧
        go.exportedName (go.fieldDeclName f.decl) = some f.exported ∧
        go.fieldSeen S f.decl = true) →
      (∀ f ∈ l, HoldsTree (fieldRo ro f.decl f.exported) (go.fieldDeclType f.decl) f.X f.tree f.R) →
      HoldsTree ro S ⟨V, x⟩ (.struct (l.map fun f => (go.fieldDeclName f.decl, f.tree)))
        iprop([∗list] f ∈ l, f.R)
  | slice {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E : go.GoType}
      [S ↓u go.SliceType E] [go.NotLayoutModelled S] [IntoValTyped (GF := GF) V E] (s : GoSlice)
      (dq : DFrac) (l : List (ElemTree (GF := GF) V)) :
      NoFormatMethods S →
      (∀ e ∈ l, HoldsTree (W64 0) E ⟨V, e.elem⟩ e.tree e.R) →
      HoldsTree (W64 0) S ⟨GoSlice, s⟩ (.slice (l.map (·.tree)))
        iprop(s ↦*{dq} l.map (·.elem) ∗ [∗list] e ∈ l, e.R)
  | ptr {E : go.GoType} (X : GoVal (GF := GF) E) (l : Loc) (dq : DFrac) (t : Tree) (R : IProp GF) :
      NoFormatMethods (go.PointerType E) → l ≠ null → HoldsTree (W64 0) E X t R →
      HoldsTree (W64 0) (go.PointerType E) ⟨Loc, l⟩ (.ptr t) iprop(l ↦{dq} X.x ∗ R)
  | map {ro : w64} {K V : Type} [ZeroVal K] [DecidableEq K] [MapKeys K] [ZeroVal V]
      [go.IntoValInj K] [TypedPointsto (GF := GF) K] [TypedPointsto (GF := GF) V]
      {M Kt Vt : go.GoType} [M ↓u go.MapType Kt Vt] [go.NotLayoutModelled M]
      [IntoValTyped (GF := GF) K Kt] [IntoValTyped (GF := GF) V Vt] (lt : K → K → Prop)
      (kv nv : Nat) (dv : Bool) (m : Loc) (dq : DFrac) (E : GMap K V)
      (l : List (EntryTree (GF := GF) K V)) :
      Quiet ro M → KeyOrder (GF := GF) Kt lt →
      go.kindOf (_root_.Perennial.underlying Vt) = some kv → reflect.directIfaceN nv Vt = some dv →
      GMap.size E ≤ 2 ^ 62 →
      (∀ k v, (∃ e ∈ l, e.key = k ∧ e.elem = v) ↔ E !! k = some v) →
      l.Pairwise (fun a b => lt a.key b.key) →
      (∀ e ∈ l, HoldsTree (reflect.flagRo ro) Kt ⟨K, e.key⟩ e.keyTree iprop(emp)) →
      (∀ e ∈ l, HoldsTree (reflect.flagRo ro) Vt ⟨V, e.elem⟩ e.elemTree e.R) →
      HoldsTree ro M ⟨Loc, m⟩ (.map (l.map fun e => (e.keyTree, e.elemTree)))
        iprop(reflect.ownMapOrNil m dq E ∗ [∗list] e ∈ l, e.R)

end vals

end fmt

end Perennial
