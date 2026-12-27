/-
What `%v` writes for a value that `fmt` prints by reflection (`printValue`): the vocabulary of the
specs of structs, interfaces and maps.

* `Tree`: a printable value as a tree (booleans, integers, strings, interfaces, structs, maps),
  and `Tree.text`, what `%v` writes for it.
* `HoldsTree ro T X t R`: the value `X` of the Go type `T` is the tree `t`. `R` is what the
  printing reads besides the variable that holds `X`: the contents of the maps in it.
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

/-- A value `%v` prints by reflection. -/
inductive Tree where
  | bool (b : Bool)
  | int (z : Int)
  | str (s : GoString)
  /-- A nil interface. -/
  | nil
  /-- An interface that holds a value. -/
  | iface (t : Tree)
  /-- A struct, field by field. -/
  | struct (fs : List Tree)
  /-- A map (nil or not): its entries, in the order of the keys. -/
  | map (es : List (Tree × Tree))

/-- The strings `xs`, separated by spaces. -/
def spaced : List GoString → GoString
  | [] => []
  | [x] => x
  | x :: y :: xs => x ++ W8 32 :: spaced (y :: xs)

mutual

/-- What `%v` writes for a tree: `{a b c}` for a struct, `map[k:v k:v]` for a map, `<nil>` for a nil
interface, and what an interface holds for another. -/
def Tree.text : Tree → GoString
  | .bool b => if b then go!"true" else go!"false"
  | .int z => decimalPad 0 z
  | .str s => s
  | .nil => go!"<nil>"
  | .iface t => t.text
  | .struct fs => W8 123 :: (spaced (Tree.texts fs) ++ [W8 125])
  | .map es => go!"map[" ++ (spaced (Tree.entryTexts es) ++ [W8 93])

/-- The texts of the fields of a struct. -/
def Tree.texts : List Tree → List GoString
  | [] => []
  | t :: ts => t.text :: Tree.texts ts

/-- `k:v` for each entry of a map. -/
def Tree.entryTexts : List (Tree × Tree) → List GoString
  | [] => []
  | (k, v) :: es => (k.text ++ W8 58 :: v.text) :: Tree.entryTexts es

end

theorem Tree.texts_eq (ts : List Tree) : Tree.texts ts = ts.map Tree.text := by
  induction ts with
  | nil => simp [Tree.texts]
  | cons t ts ih => simp [Tree.texts, ih]

theorem Tree.entryTexts_eq (es : List (Tree × Tree)) :
    Tree.entryTexts es = es.map fun e => e.1.text ++ W8 58 :: e.2.text := by
  induction es with
  | nil => simp [Tree.entryTexts]
  | cons e es ih => obtain ⟨k, v⟩ := e; simp [Tree.entryTexts, ih]

/-! ## Read-only bits -/

/-- The read-only bits (`flag & 96`) of the `Value` of the field `fd` of a struct whose `Value` has
the read-only bits `ro`, as Go's `Value.Field` sets them (`reflect.fieldFlag`; `ex`: whether the
field is exported). -/
def fieldRo (ro : w64) (fd : go.field_decl) (ex : Bool) : w64 :=
  ro &&& W64 32 ||| (if ex then W64 0 else if go.isEmbeddedField fd then W64 64 else W64 32)

/-! ## Which Go values the trees are -/

section types
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- `T` implements none of `Formatter`, `error` and `Stringer`, whose methods `handleMethods` calls
for `%v`. -/
def NoFormatMethods (T : go.GoType) : Prop :=
  go.typeSetContains T Formatter.ty = false ∧
  go.typeSetContains T go.error = false ∧
  go.typeSetContains T Stringer.ty = false

/-- `fmt` calls no method of a value of type `T` whose `Value` has the read-only bits `ro`: it may
not be read out of the `Value` (it is below an unexported field), or it has no formatting method. -/
def Quiet (ro : w64) (T : go.GoType) : Prop := ro = W64 0 → NoFormatMethods T

end types

section vals
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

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
methods, which it must not have (`Quiet`). `R` holds the contents of the maps in `X`, at any
fractions.

* a boolean, an integer or a string, of a predeclared or a defined type;
* a nil interface, or an interface holding a printable value;
* a struct whose values an interface does not store in its data word (`directIfaceN`: one pointer-
  shaped field is such a word, on which the model of `Value.Field` is stuck), without blank fields
  and with ASCII field names, all exported unless the type is one of `go.privateFieldsSeen`: the points-to of the struct is that of its fields;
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
      HoldsTree ro S ⟨V, x⟩ (.struct (l.map (·.tree))) iprop([∗list] f ∈ l, f.R)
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
