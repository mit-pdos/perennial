/-
`kindOf` and `typeQuery` (`Perennial/GooseLang/Ext/Reflect/`) on unnamed and predeclared types:
the rows reflect gives; and the struct fields that `FieldRefAt` gives.
-/
module

public import Perennial.Golang.Theory.Reflect

@[expose] public section

namespace Perennial

section tests

-- Unfold the predeclared types, so that `kindOf` compares their names; `layoutModelled` of an
-- unnamed type is false (`NotLayoutModelled`'s instances).
attribute [local simp] go.kindOf List.find? go.bool go.int go.int8 go.int16 go.int32 go.int64
  go.uint go.uint8 go.uint16 go.uint32 go.uint64 go.uintptr go.float32 go.float64 go.complex64
  go.complex128 go.string «unsafe».Pointer go.NotLayoutModelled.not_layout_modelled
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] [go.PreSemantics]

/-- No model changes `int`. -/
@[local simp] theorem layoutModelled_int : go.layoutModelled (go.Named go!"int" []) = false := by
  decide

example : go.kindOf go.bool = some 1 := by simp
example : go.kindOf go.int = some 2 := by simp
example : go.kindOf go.uint8 = some 8 := by simp
example : go.kindOf go.string = some 24 := by simp
example : go.kindOf «unsafe».Pointer = some 26 := by simp
example (e : go.GoType) : go.kindOf (go.SliceType e) = some 23 := rfl
example : go.kindOf go.error = some 20 := rfl
example : go.kindOf (go.UntypedType go!"int") = none := by simp

example : go.typeQuery .kind go.int 0 = some #(W64 2) := by
  rw [go.typeQuery, go.is_underlying (t := go.int)]
  simp

example (e : go.GoType) : go.typeQuery .kind (go.PointerType e) 0 = some #(W64 22) := by
  simp [go.typeQuery, go.is_underlying]

example (k v : go.GoType) : go.typeQuery .elem (go.MapType k v) 0 = some #(go.tok v) := by
  simp [go.typeQuery, go.is_underlying]

example (k v : go.GoType) : go.typeQuery .key (go.MapType k v) 0 = some #(go.tok k) := by
  simp [go.typeQuery, go.is_underlying]

example (e : go.GoType) : go.typeQuery .len (go.ArrayType 3 e) 0 = some #(W64 3) := by
  simp [go.typeQuery, go.is_underlying]

/-- `struct { A int; _ int; T }`: three fields; field 0's type is `int`, field 1's name is `_`,
field 2 is embedded and named by its type. -/
example (t : go.GoType) :
    let st := go.StructType [go.FieldDecl go!"A" go.int, go.FieldDecl go!"_#1" go.int,
      go.EmbeddedField go!"T" t]
    go.typeQuery .numField st 0 = some #(W64 3) ∧
    go.typeQuery .fieldName st 1 = some #go!"_" ∧
    go.typeQuery .fieldName st 2 = some #go!"T" ∧
    go.typeQuery .fieldType st 0 = some #(go.tok go.int) ∧
    go.typeQuery .fieldEmbedded st 0 = some #false ∧
    go.typeQuery .fieldEmbedded st 2 = some #true ∧
    go.typeQuery .fieldName st 3 = none ∧
    go.typeQuery .fieldType st 3 = none := by
  simp [go.typeQuery, go.is_underlying, go.listAt, go.fieldNameOf, go.isEmbeddedField,
    go.fieldDeclName, go.fieldDeclType, go.isBlankField]

/-! ## Types a model changes (`go.layoutModelled`) are opaque

The minimal program of Upamanyu's rule (etcd-grove#40): `type S struct{ mu sync.Mutex; n int }`
with a redefined `Mutex`. Here the redefined type is `sync.copyChecker`, which `sync`'s Go model
redefines and goose lists in `go.layoutModelledNames`. -/

/-- `sync.copyChecker`. -/
abbrev modelledTy : go.GoType := go.Named go!"sync.copyChecker" []

example : go.layoutModelled modelledTy = true := by decide
example : go.layoutModelled (go.Named go!"reflect.rtype" []) = true := by decide
example : go.layoutModelled (go.Named go!"internal/reflectlite.rtype" []) = true := by decide
example : go.layoutModelled (go.Named go!"sync.Mutex" []) = false := by decide

/-- The fields of `S`: `mu sync.copyChecker; n int`. -/
abbrev sFields : List go.field_decl := [go.FieldDecl go!"mu" modelledTy, go.FieldDecl go!"n" go.int]

/-- `Kind(S)`, `NumField(S)`, `Field(i).Name` and `Field(i).Type` answer as in Go, for a defined
`S` (not itself changed by a model) of underlying type `struct{ mu Mutex; n int }`. -/
example (S : go.GoType) [S ↓u go.StructType sFields] (hS : go.layoutModelled S = false) :
    go.typeQuery .kind S 0 = some #(W64 25) ∧
    go.typeQuery .numField S 0 = some #(W64 2) ∧
    go.typeQuery .fieldName S 0 = some #go!"mu" ∧
    go.typeQuery .fieldName S 1 = some #go!"n" ∧
    go.typeQuery .fieldType S 0 = some #(go.tok modelledTy) ∧
    go.typeQuery .fieldType S 1 = some #(go.tok go.int) := by
  simp [go.typeQuery, go.is_underlying, hS, go.listAt, go.fieldNameOf, go.fieldDeclName,
    go.fieldDeclType, go.isBlankField]

/-- Every question about `Mutex` itself is stuck (none), except `identByName`, which reads only
its name. -/
example (q : go.TypeQ) (hq : q ≠ .identByName) (i : Int) : go.typeQuery q modelledTy i = none := by
  unfold go.typeQuery
  rw [ite_eq_left ⟨by decide, hq⟩]

example : go.typeQuery .identByName modelledTy 0 = some #true := by
  simp [go.typeQuery, go.identByName]

/-- `TypeOf(reflect.TypeOf(0)).Kind()`: `TypeOf` of a `Type` gives the token of the model's
`rtype`, whose kind is stuck. -/
example : go.typeQuery .kind (go.Named go!"reflect.rtype" []) 0 = none := by
  unfold go.typeQuery
  rw [ite_eq_left ⟨by decide, by decide⟩]

/-- A type declared over one a model changes (etcd-grove#40, condition 5). For
`type M primitive.Mutex`, Go's `reflect.TypeOf(M{}).Kind()` is `Struct` (25): `M`'s underlying type
is the real `primitive.Mutex`'s, a struct. goose translated `M` (before it refused such a
declaration) with `underlying M = underlying primitive.Mutex.ty`, the trusted model's `bool`, and
`go.layoutModelled` did not name `M`: `typeQuery .kind` answered `Bool` (1). goose now refuses the
declaration (`checkModelDecls`, test `goose/testdata/negative-tests/modeldecl_over`). -/
example (M : go.GoType) (hM : go.layoutModelled M = false)
    (hu : underlying M = underlying (go.Named go!"github.com/goose-lang/primitive.Mutex" []))
    (hmu : underlying (go.Named go!"github.com/goose-lang/primitive.Mutex" []) = go.bool) :
    go.typeQuery .kind M 0 = some #(W64 1) := by
  simp [go.typeQuery, hM, hu, hmu]

end tests

/-! ## The fields `FieldRefAt` gives

An exported field, and an unexported one of the types `go.privateFieldsSeen` only. Each type below
differs in an unexported field between Go and a model, or is a type a program makes of
`atomic.Value` or of such a one. The Go programs are in
`goose/model/reflect/harness/diff/private_test.go`. -/

example : go.fieldSeen (go.Named go!"sync/atomic.Value" []) (go.FieldDecl go!"v" go.any) = true := by
  decide
example (s : go.GoType) (t : go.GoType) : go.fieldSeen s (go.FieldDecl go!"A" t) = true := rfl
example (s : go.GoType) (t : go.GoType) : go.fieldSeen s (go.EmbeddedField go!"Inner" t) = true :=
  rfl
/-- `É`: not modelled, whatever the type. -/
example (s : go.GoType) (t : go.GoType) : go.fieldSeen s (go.FieldDecl go!"É" t) = false := rfl

/-- The types of the programs, each with the name of an unexported field. -/
abbrev unseen : List (go.GoType × GoString) :=
  [(go.Named go!"strings.Builder" [], go!"addr"), (go.Named go!"sync.Pool" [], go!"localSize"),
    (go.Named go!"runtime.Frames" [], go!"callers"), (go.Named go!"math/big.Int" [], go!"abs"),
    -- `type V atomic.Value`, `type B strings.Builder`, `struct{ v any }`, `struct{ inner }`
    (go.Named go!"m.V" [], go!"v"), (go.Named go!"m.B" [], go!"addr"),
    (go.StructType [go.FieldDecl go!"v" go.any], go!"v"),
    (go.StructType [go.EmbeddedField go!"inner" (go.Named go!"m.inner" [])], go!"inner")]

theorem unseen_fields : ∀ p ∈ unseen, go.exportedName p.2 = some false ∧
    go.privateFieldsSeen p.1 = false := by
  intro p hp
  simp only [unseen, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by first | rfl | decide⟩

section step
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt reflectExt] [GoGlobalContext]
variable [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics]

/-- `FieldRefAt(p, i)` (`Value.Field`) of a pointer to an `S` whose `i`th field `f` is not exported
has no step, unless `S` is one of `go.privateFieldsSeen`. -/
theorem no_step_unexported (tf : GoTypeFns) (S : go.GoType) (fs : List go.field_decl)
    (hS : tf.underlying S = go.StructType fs) (i : w64) (fd : go.field_decl)
    (hfd : fs[sint.nat i]? = some fd) (hex : go.exportedName (go.fieldDeclName fd) = some false)
    (hp : go.privateFieldsSeen S = false) (l : Loc) (e' : Expr) :
    ¬ ReflectOpStep tf "FieldRefAt" (PairV #(interface.mkOk (go.PointerType S) #l) #i) e' := by
  intro h
  simp only [ReflectOpStep, go.TypeQ.ofOp_FieldRefAt] at h
  obtain ⟨s, fs', l', i', fd', hv, hs, -, -, -, hfd', -, hseen, -⟩ := h
  injection hv with hv1 hv2
  obtain ⟨hs', -⟩ := go.mkOk_val_inj hv1
  injection hs' with hs'
  subst hs'
  obtain rfl := go.intoVal_inj hv2
  rw [hS] at hs
  injection hs with hs
  subst hs
  rw [hfd] at hfd'
  injection hfd' with hfd'
  subst hfd'
  rw [go.fieldSeen, hex, hp] at hseen
  exact Bool.noConfusion hseen

/-- So at the types of the programs. -/
example (p : go.GoType × GoString) (hp : p ∈ unseen) (tf : GoTypeFns) (fs : List go.field_decl)
    (hS : tf.underlying p.1 = go.StructType fs) (i : w64) (fd : go.field_decl)
    (hfd : fs[sint.nat i]? = some fd) (hn : go.fieldDeclName fd = p.2) (l : Loc) (e' : Expr) :
    ¬ ReflectOpStep tf "FieldRefAt" (PairV #(interface.mkOk (go.PointerType p.1) #l) #i) e' :=
  no_step_unexported tf p.1 fs hS i fd hfd (by rw [hn]; exact (unseen_fields p hp).1)
    (unseen_fields p hp).2 l e'

end step

end Perennial
