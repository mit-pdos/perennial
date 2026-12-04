# Reflection: the deferred operations, rows and shapes (removed 2026-11-28)

Untrusted documentation. Upamanyu approved landing the reflection extension `reflectExt`
(etcd-grove#40, 2026-11-28 23:19Z, D1) **minus its unused trusted surface**: the ten `TypeQuery`
rows no stub emits, the `FuncResolveAt` shapes `slice`, `map`, `ptr` and `chan`, and the
operations `FieldRefAt` and `ArraySliceAt`. Each comes back with the stage (S1–S3, S7 of the
reflection plan, etcd-grove#40) that needs it and the program that needs it (#40 23:20Z: keep
them recoverable). This file keeps them: their exact Lean text, what they are for, the design
decisions and review findings about them, and the known gaps for re-adding them.

**The pre-removal state** is branch `reflect-ext-full/2026-11-28` (Perennial `a1088e4c5`): its
`Perennial/GooseLang/Ext/Reflect/{Impl,Specs}.lean`, `Perennial/Golang/Theory/Reflect.lean`,
`Perennial/TrustedCode/internal/reflectcore.lean`, `Perennial/Code/internal/reflectcore.toml`,
`goose/model/overlay/internal/reflectcore/core.go` and the evidence harness
`goose/model/reflect/harness/reflectcore/{core_harness,primitives_test}.go`,
`goose/model/reflect/harness/diff/layout_test.go`, and the `typeQuery` examples of
`Perennial/Tests/ReflectTypeQuery.lean` (`key`, `chanDir`, `fieldName`, `fieldEmbedded`, the
function rows, `numTypeArgs`) hold everything below, with its proofs and Go
tests. The harness keeps the deferred rows' and shapes' Go cases and tests, made stuck by its `Deferred`
and `DeferredShape` sets (`reflectcore/core_harness.go`): re-adding one starts with deleting it there.
Re-adding an item is: restore its text from there (below, verbatim), its stub (TrustedCode
and `core.go`, and the toml's `trusted` list), its WP lemma, its harness case and tests, and a
model function that calls it; then the trusted review (`.agents/skills/review-trusted`).

## What stays

`TypeQuery` rows `kind, elem, len, numField, fieldType, underlying, identByName`; shapes `self`
and `deref`; operations `FuncResolveAt`, `ConvertAt`, `EqNilAt`. These are what the stubs of
`TrustedCode/internal/reflectcore.lean` emit, i.e. what the reflect/reflectlite models reach.

**Slices without the `slice` shape (2026-12-04, branch `reflect-new-set`).** `reflect`'s `MakeSlice`,
`Append`, `Value.{Len,Cap,Index,SetLen,Grow}` on slices are modelled without re-adding the shape:
the stubs `MakeSliceAt`, `SliceLen`, `SliceCap`, `SliceIndex`, `SliceSetLen`, `SliceGrow` dispatch
on the element type's token with the existing `[deref self]` shape, and the model passes the slice
variable as `*[]E` (`Value.slicePtr`: `ConvertAt` of `*S` to `*underlying(S)`, which the existing
pointer conversion covers). So the `slice` shape stays deferred: nothing needs it.

## What each removed item is for

| Item | `reflect` API it models | Stage | Real users (go1.27.3) |
|---|---|---|---|
| row `numTypeArgs` | `Type.Name`/`String` of a generic instance (the plan keeps those stuck) | S1 | none needed |
| row `key` | `Type.Key` | S1 | `encoding/gob` (`type.go:511`, `encode.go:530`, `decode.go:605-609,871,1073`) |
| row `chanDir` | `Type.ChanDir`, `String` of channel types | S1 | none in gob/rpc |
| row `fieldName` | `Type.Field(i).Name`, `Value.Field`'s read-only flag | S2 | gob (`type.go:541`, `encoder.go:121`, `encode.go:606`), `FieldByName` (`decode.go:1172`) |
| row `fieldEmbedded` | `StructField.Anonymous`, the `FieldByName` walk | S2 | gob `decode.go:1172` |
| rows `numIn`, `inType`, `numOut`, `outType` | `Type.NumIn/In/NumOut/Out` | S1 | `net/rpc` `suitableMethods` (`server.go:296-333`), on `Method.Type`, reachable only through a method row (`methodType`, never implemented) |
| row `variadic` | `Type.IsVariadic`, `String` of func types | S1 | none in gob/rpc |
| shape `slice`, `map` | the S3 helpers instantiated at a slice's/map's element types (`sliceLen`, `sliceIndex`, `makeSlice`, `mapIndex`, `mapAssign`, `makeMap`, ... as `[deref slice]`, `[deref map]`) | S3 | `net/rpc` (`server.go:577-582`), gob throughout |
| shape `ptr` | none planned (no `[ptr]` row in the plan's helper table) | — | none |
| shape `chan` | channel helpers, "if needed" | S7 | none in gob/rpc |
| op `FieldRefAt` | `Value.Field`/`FieldByIndex`/`FieldByName` | S2 | gob `encode.go:320`, `decode.go:489` |
| op `ArraySliceAt` | `Value.Index`/`Slice` on arrays | S2 | gob's array encode/decode |

## Design decisions and review findings

- **`FieldRefAt`/`ArraySliceAt` were kept deliberately until now**: Upamanyu, 2026-11-25 (#40
  7154452278): "keep `FieldRefAt`, `ArraySliceAt` and `PointerOfAt`, but add a note that our
  reflect Go model does not use them yet" (Perennial `d9a0a99d0`). `PointerOfAt` was then
  deferred to S5 and removed (design study change 3, `b70e1c7f3`; its map and slice rows only, when
  it returns). The ten rows had no decision of their own: they were the rows of the plan's P7 table
  (`fe8263a01`, S0) that have a `typeQuery` answer, kept when the move to the extension
  (`4fc8b3040`) dropped the rows without one (`name, pkgName, fieldTag, fieldPkg, numMethod,
  methodId, methodType`); `arrayOf` went earlier (study change 2: unused, and a constructor; a
  `TypeMake` instruction is planned for S3's `FuncOf`/`MapOf`/`ArrayOf`/`ChanOf`).
- **The `layoutModelled` guard** (`Impl.lean`'s header): a type whose layout a Go model changes is
  opaque to reflection. `typeQuery` answers nothing about one but `identByName` (so every removed
  row was under the guard), and `FieldRefAt`/`ArraySliceAt` required `layoutModelled = false` of
  the struct/array type they read (`hm` below). Item 1's review (#40, finding 5) found the guard
  missed defined types over a listed type (`type M primitive.Mutex`); goose now refuses a type
  declared over one (`checkModelDecls`). A re-added operation that reads a representation must
  take the guard of every type it reads (a field's type too, if it reads into it).
- **`FieldRefAt`'s premises**: the pointer non-null (Go's `&(*p).f` panics on nil), the index in
  range, and the field **not blank** (`_` fields: goose names them `_#k`, and `reflect` gives no
  address of a blank field's value it would let one write: `Value.Field` of a blank field is
  read-only); the struct is the *underlying* type of the dynamic pointee type `s` (a defined struct
  type), read with `tf.underlying`. Its result is the field's address typed `*F` in `any`, as Go's
  `any(&(*p).f)`.
- **`ArraySliceAt`**: `(*p)[:]`, len = cap = `n`, non-null pointer; for `n = 0` Go's slice of a
  zero-length array is non-nil with the array's address (the harness checks it: `TestArraySliceAt`).
- **Shapes**: `slice`/`map`/`ptr`/`chan` read `tf.underlying d` of the dispatch type, unlike `self`
  and `deref`, which read only `d`'s syntax. The design note (#40 7225281637) records that nothing
  used them. `chan c` matches the channel's direction exactly.
- **Evidence**: `goose/model/reflect/harness` writes each case in Go over the real `reflect`
  (`reflectcore/core_harness.go`) and checks it against the Go operation of its template, and that
  it is stuck where Go panics (`primitives_test.go`'s `TestFieldRefAt`, `TestArraySliceAt`;
  `diff/layout_test.go` for the guard). The adversarial review a53d8 (#40, at `c2869fd18`) found the
  extension's relation the same as item 1's per operation, these included, with no FAIL.

## Known gaps for re-adding them

- **Type identity of unnamed composite types.** `directlyAssignable` (`reflectlite/type.go:201-227`)
  is stuck when `T == V` for a type `TypeIdentByName` does not cover, so `Value.Set` of an unnamed
  `map[string]int` or `[]T` stays stuck until token equality is Go's type identity for composite
  types (struct tags, qualified unexported field names: the plan's C1/C2; `error` vs
  `interface{ Error() string }`, `docs/KNOWN_LIMITATIONS.md` F1). Type-keyed maps (gob's `Register`)
  can alias distinct Go types for the same reason.
- **Methods.** No row yields a method's func type (`numMethod`, `methodId`, `methodType` were never
  implemented), so `numIn`..`outType` are reachable for `net/rpc` only once one exists; and there is
  no method-value/method-expression operation and no `CallAt` (plan P8/P9; the design study
  recommends one signature-driven `CallAt`).
- **Names.** `Type.Name`/`String`/`PkgPath` need a `name` row and C2 (`pkgName`), which `net/rpc`
  and gob use on their normal paths.
- Real `net/rpc` + gob needs S1+S2+S3+S7 plus `sync.Map` and the template packages: far beyond these
  items (etcd-grove's `reflect-unused-and-netrpc` analysis, 2026-11-28).

## The removed Lean text, verbatim

### `Perennial/GooseLang/Ext/Reflect/Impl.lean`

The `ChanDir` decidability (only `Shape.chan` used it), and the removed `Shape` constructors:

```lean
instance : DecidableEq ChanDir := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse nofun

/-- How the dynamic type `d` of a dispatch argument of `FuncResolveAt` gives type arguments
(`GoTypeFns.shapeArgs`). -/
inductive Shape where
  /-- `[d]` -/
  | self
  /-- `[d, e]` for `d`'s underlying type `[]e` -/
  | slice
  /-- `[d, k, v]` for `d`'s underlying type `map[k]v` -/
  | map
  /-- `[d, e]` for `d`'s underlying type `*e` -/
  | ptr
  /-- `[d, e]` for `d`'s underlying type `chan e` of direction `c` -/
  | chan (c : ChanDir)
  /-- `s` applied to `t`, for `d` the unnamed `*t` -/
  | deref (s : Shape)
deriving DecidableEq
```

The full `TypeQ` and `TypeQ.ofOp`:

```lean
/-- A fact about a type that `TypeQuery` reads (`GoTypeFns.typeQuery`). -/
inductive TypeQ where
  | kind | numTypeArgs | elem | key | len | chanDir | numField | fieldName | fieldType
  | fieldEmbedded | numIn | inType | numOut | outType | variadic | underlying | identByName
deriving DecidableEq

/-- The `TypeQ` of an operation name: `"TypeQuery.<q>"`. -/
def TypeQ.ofOp : String → Option TypeQ
  | "TypeQuery.kind" => some .kind
  | "TypeQuery.numTypeArgs" => some .numTypeArgs
  | "TypeQuery.elem" => some .elem
  | "TypeQuery.key" => some .key
  | "TypeQuery.len" => some .len
  | "TypeQuery.chanDir" => some .chanDir
  | "TypeQuery.numField" => some .numField
  | "TypeQuery.fieldName" => some .fieldName
  | "TypeQuery.fieldType" => some .fieldType
  | "TypeQuery.fieldEmbedded" => some .fieldEmbedded
  | "TypeQuery.numIn" => some .numIn
  | "TypeQuery.inType" => some .inType
  | "TypeQuery.numOut" => some .numOut
  | "TypeQuery.outType" => some .outType
  | "TypeQuery.variadic" => some .variadic
  | "TypeQuery.underlying" => some .underlying
  | "TypeQuery.identByName" => some .identByName
  | _ => none
```

Helpers only the removed rows used:

```lean
/-- `reflect.ChanDir`: `RecvDir` 1, `SendDir` 2, `BothDir` 3. -/
def chanDirOf : go.ChanDir → Nat
  | .recvonly => 1
  | .sendonly => 2
  | .sendrecv => 3

/-- `reflect.StructField.Name`: goose names the blank fields `_#k`. -/
def fieldNameOf (fd : go.field_decl) : GoString :=
  if isBlankField (fieldDeclName fd) then go!"_" else fieldDeclName fd

def isEmbeddedField : go.field_decl → Bool
  | go.field_decl.Field _ _ _ => false
  | go.field_decl.Embedded _ _ _ => true
```

`Shape.toVal`, with the removed shapes' literals:

```lean
/-- A shape as a value: distinct integer literals for the shapes other than `deref`, and
`deref s` as `s`'s value paired with the unit literal. -/
def Shape.toVal : Shape → val
  | .self => LitV (LitInt 0)
  | .slice => LitV (LitInt 1)
  | .map => LitV (LitInt 2)
  | .ptr => LitV (LitInt 3)
  | .chan .recvonly => LitV (LitInt 4)
  | .chan .sendonly => LitV (LitInt 5)
  | .chan .sendrecv => LitV (LitInt 6)
  | .deref s => PairV (LitV LitUnit) s.toVal
```

`GoTypeFns.shapeArgs`:

```lean
/-- The type arguments that the shape `s` gives for a dispatch argument of dynamic type `d`. -/
def shapeArgs : go.Shape → go.GoType → Option (List go.GoType)
  | .self, d => some [d]
  | .slice, d => match tf.underlying d with | go.SliceType e => some [d, e] | _ => none
  | .map, d => match tf.underlying d with | go.MapType k v => some [d, k, v] | _ => none
  | .ptr, d => match tf.underlying d with | go.PointerType e => some [d, e] | _ => none
  | .chan c, d => match tf.underlying d with
    | go.ChannelType c' e => if c = c' then some [d, e] else none
    | _ => none
  | .deref s, d => match d with | go.PointerType t => shapeArgs s t | _ => none
```

`GoTypeFns.typeQuery`, all rows:

```lean
/-- `TypeQuery q`'s result for the type `t` and the index `i`. Ints are Go `int`s, types tokens.
Each row's Go template, for `T` the type `t` (`reflect.TypeFor[T]()`, `i` the index), is in its
comment. None for a `layoutModelled` `t` (the guard, in the module docstring), except
`identByName`, which reads only the type's name. -/
noncomputable def typeQuery (q : go.TypeQ) (t : go.GoType) (i : Int) : Option val :=
  if go.layoutModelled t ∧ q ≠ .identByName then none else
  match q, tf.underlying t with
  -- `T.Kind()`
  | .kind, u => (go.kindOf u).map fun k => #(W64 k)
  -- the number of `T`'s type arguments
  | .numTypeArgs, _ => match t with
    | go.Named _ args => some #(W64 args.length)
    | _ => some #(W64 0)
  -- `T.Elem()`
  | .elem, go.PointerType e | .elem, go.SliceType e | .elem, go.ArrayType _ e
  | .elem, go.ChannelType _ e | .elem, go.MapType _ e => some #(go.tok e)
  -- `T.Key()`
  | .key, go.MapType k _ => some #(go.tok k)
  -- `T.Len()`
  | .len, go.ArrayType n _ => some #(W64 n)
  -- `T.ChanDir()`
  | .chanDir, go.ChannelType d _ => some #(W64 (go.chanDirOf d))
  -- `T.NumField()`
  | .numField, go.StructType fs => some #(W64 fs.length)
  -- `T.Field(i).Name`
  | .fieldName, go.StructType fs => (go.listAt fs i).map fun fd => #(go.fieldNameOf fd)
  -- `T.Field(i).Type`
  | .fieldType, go.StructType fs => (go.listAt fs i).map fun fd => #(go.tok (go.fieldDeclType fd))
  -- `T.Field(i).Anonymous`
  | .fieldEmbedded, go.StructType fs => (go.listAt fs i).map fun fd => #(go.isEmbeddedField fd)
  -- `T.NumIn()`
  | .numIn, go.FunctionType (go.Signature ins _ _) => some #(W64 ins.length)
  -- `T.In(i)`
  | .inType, go.FunctionType (go.Signature ins _ _) => (go.listAt ins i).map fun e => #(go.tok e)
  -- `T.NumOut()`
  | .numOut, go.FunctionType (go.Signature _ _ outs) => some #(W64 outs.length)
  -- `T.Out(i)`
  | .outType, go.FunctionType (go.Signature _ _ outs) => (go.listAt outs i).map fun e => #(go.tok e)
  -- `T.IsVariadic()`
  | .variadic, go.FunctionType (go.Signature _ v _) => some #v
  -- the token of `T`'s underlying type (Lean's: a defined struct type's has no tags)
  | .underlying, u => some #(go.tok u)
  -- `identByName t`: whether token equality is Go's type identity at `T`
  | .identByName, _ => some #(go.identByName t)
  | _, _ => none

```

`ReflectOpStep`'s `FieldRefAt` and `ArraySliceAt` cases:

```lean
  /- Go template: `any(&(*p).f)` for `p : *S`, at `S = s`, `f` the `i`th field of the struct
  type `s`. Not yet used by the reflect Go model (`goose/model/overlay`); planned for S2:
  `Value.Field`/`FieldByName`. -/
  | "FieldRefAt" => ∃ (s : go.GoType) (fs : List go.field_decl) (l : Loc) (i : w64)
      (fd : go.field_decl),
      v = PairV #(interface.mkOk (go.PointerType s) #l) #i ∧
      tf.underlying s = go.StructType fs ∧ go.layoutModelled s = false ∧
      l ≠ null ∧ 0 ≤ sint.Z i ∧ fs[sint.nat i]? = some fd ∧
      go.isBlankField (go.fieldDeclName fd) = false ∧
      e' = gl(Convert (go.PointerType (go.fieldDeclType fd)) go.any
        (StructFieldRef s (go.fieldDeclName fd) (Val #l)))
  /- Go template: `any((*p)[:])` for `p : *A`, at `A = a`, an array type. Not yet used by the
  reflect Go model (`goose/model/overlay`); planned for S2: `Value.Index` on arrays. -/
  | "ArraySliceAt" => ∃ (a e : go.GoType) (n : Int) (l : Loc),
      v = #(interface.mkOk (go.PointerType a) #l) ∧
      tf.underlying a = go.ArrayType n e ∧ go.layoutModelled a = false ∧ l ≠ null ∧
      e' = gl(Convert (go.SliceType e) go.any (Slice (go.ArrayType n e) (#l, #(W64 0), #(W64 n))))
```

### `Perennial/GooseLang/Ext/Reflect/Specs.lean`

The ambient `go.shapeArgs` and `go.typeQuery` (the removed cases are those of the shapes and rows above), the shapes' decoding, and the operations' lemmas:

```lean
def shapeArgs : Shape → go.GoType → Option (List go.GoType)
  | .self, d => some [d]
  | .slice, d => match underlying d with | go.SliceType e => some [d, e] | _ => none
  | .map, d => match underlying d with | go.MapType k v => some [d, k, v] | _ => none
  | .ptr, d => match underlying d with | go.PointerType e => some [d, e] | _ => none
  | .chan c, d => match underlying d with
    | go.ChannelType c' e => if c = c' then some [d, e] else none
    | _ => none
  | .deref s, d => match d with | go.PointerType t => shapeArgs s t | _ => none

/-- `shapeArgs` of each shape and dispatch type, concatenated; none if the lengths differ. -/
def shapesArgs : List Shape → List go.GoType → Option (List go.GoType)
  | [], [] => some []
  | s :: shs, d :: ds => do
    let ts ← shapeArgs s d
    let ts' ← shapesArgs shs ds
    pure (ts ++ ts')
  | _, _ => none

/-- `TypeQuery q`'s result for the type `t` and the index `i` (`GoTypeFns.typeQuery`). -/
noncomputable def typeQuery (q : TypeQ) (t : go.GoType) (i : Int) : Option val :=
  if layoutModelled t ∧ q ≠ .identByName then none else
  match q, underlying t with
  | .kind, u => (kindOf u).map fun k => #(W64 k)
  | .numTypeArgs, _ => match t with
    | go.Named _ args => some #(W64 args.length)
    | _ => some #(W64 0)
  | .elem, go.PointerType e | .elem, go.SliceType e | .elem, go.ArrayType _ e
  | .elem, go.ChannelType _ e | .elem, go.MapType _ e => some #(tok e)
  | .key, go.MapType k _ => some #(tok k)
  | .len, go.ArrayType n _ => some #(W64 n)
  | .chanDir, go.ChannelType d _ => some #(W64 (chanDirOf d))
  | .numField, go.StructType fs => some #(W64 fs.length)
  | .fieldName, go.StructType fs => (listAt fs i).map fun fd => #(fieldNameOf fd)
  | .fieldType, go.StructType fs => (listAt fs i).map fun fd => #(tok (fieldDeclType fd))
  | .fieldEmbedded, go.StructType fs => (listAt fs i).map fun fd => #(isEmbeddedField fd)
  | .numIn, go.FunctionType (go.Signature ins _ _) => some #(W64 ins.length)
  | .inType, go.FunctionType (go.Signature ins _ _) => (listAt ins i).map fun e => #(tok e)
  | .numOut, go.FunctionType (go.Signature _ _ outs) => some #(W64 outs.length)
  | .outType, go.FunctionType (go.Signature _ _ outs) => (listAt outs i).map fun e => #(tok e)
  | .variadic, go.FunctionType (go.Signature _ v _) => some #v
  | .underlying, u => some #(tok u)
  | .identByName, _ => some #(identByName t)
  | _, _ => none


/-- The shape of a value (the inverse of `go.Shape.toVal`). -/
def go.Shape.ofVal : val → Option go.Shape
  | PairV (LitV LitUnit) v => (go.Shape.ofVal v).map .deref
  | LitV (LitInt n) =>
    if n = 0 then some .self else if n = 1 then some .slice else if n = 2 then some .map
    else if n = 3 then some .ptr else if n = 4 then some (.chan .recvonly)
    else if n = 5 then some (.chan .sendonly) else if n = 6 then some (.chan .sendrecv) else none
  | _ => none

theorem go.Shape.ofVal_toVal (s : go.Shape) : go.Shape.ofVal s.toVal = some s := by
  induction s with
  | deref s ih => simp only [go.Shape.toVal, go.Shape.ofVal, ih, Option.map_some]
  | chan c => cases c <;> simp only [go.Shape.toVal, go.Shape.ofVal] <;> decide
  | _ => simp only [go.Shape.toVal, go.Shape.ofVal] <;> decide


theorem go.TypeQ.ofOp_FieldRefAt : go.TypeQ.ofOp "FieldRefAt" = none := rfl
theorem go.TypeQ.ofOp_ArraySliceAt : go.TypeQ.ofOp "ArraySliceAt" = none := rfl

/-- `FieldRefAt`: `&(*p).f` boxed in `any`, for the `i`th field `f` of the struct type `st`. -/
theorem wp_reflect_FieldRefAt (st : go.GoType) (fs : List go.field_decl) (l : Loc) (i : w64)
    (fd : go.field_decl) (hst : underlying st = go.StructType fs)
    (hm : go.layoutModelled st = false) (hl : l ≠ null) (hi : 0 ≤ sint.Z i)
    (hfd : fs[sint.nat i]? = some fd) (hblank : go.isBlankField (go.fieldDeclName fd) = false)
    (Φ : val → IProp GF) :
    ▷ WP gl(Convert (go.PointerType (go.fieldDeclType fd)) go.any
        (StructFieldRef st (go.fieldDeclName fd) (Val #l))) @ s; E {{ Φ }} ⊢
      WP (ExternalOp reflectExtName "FieldRefAt"
        (Val (PairV #(interface.mkOk (go.PointerType st) #l) #i))) @ s; E {{ Φ }} := by
  apply wp_reflectStep _ _ _ rfl (by simp only [ReflectOpStep, go.TypeQ.ofOp_FieldRefAt]; exact ⟨st, fs, l, i, fd, rfl, hst, hm, hl, hi, hfd, hblank, rfl⟩)
  intro e' Hst
  simp only [ReflectOpStep, go.TypeQ.ofOp_FieldRefAt] at Hst
  obtain ⟨st', fs', l', i', fd', hv, hst', -, -, -, hfd', -, rfl⟩ := Hst
  injection hv with hv1 hv2
  obtain ⟨hs, hl'⟩ := go.mkOk_val_inj hv1
  cases hs
  obtain rfl := go.intoVal_inj hl'
  obtain rfl := go.intoVal_inj hv2
  have : go.StructType fs = go.StructType fs' := hst.symm.trans hst'
  cases this
  rw [hfd] at hfd'
  cases hfd'
  rfl

/-- `ArraySliceAt`: `(*p)[:]` boxed in `any`, for `p` a pointer to the array type `a`. -/
theorem wp_reflect_ArraySliceAt (a e : go.GoType) (n : Int) (l : Loc)
    (ha : underlying a = go.ArrayType n e) (hm : go.layoutModelled a = false) (hl : l ≠ null)
    (Φ : val → IProp GF) :
    ▷ WP gl(Convert (go.SliceType e) go.any
        (Slice (go.ArrayType n e) (#l, #(W64 0), #(W64 n)))) @ s; E {{ Φ }} ⊢
      WP (ExternalOp reflectExtName "ArraySliceAt"
        (Val #(interface.mkOk (go.PointerType a) #l))) @ s; E {{ Φ }} := by
  apply wp_reflectStep _ _ _ (GoGlobalContext.intoVal_not_panic _)
    (by simp only [ReflectOpStep, go.TypeQ.ofOp_ArraySliceAt]; exact ⟨a, e, n, l, rfl, ha, hm, hl, rfl⟩)
  intro e' Hst
  simp only [ReflectOpStep, go.TypeQ.ofOp_ArraySliceAt] at Hst
  obtain ⟨a', e'', n', l', hv, ha', -, -, rfl⟩ := Hst
  obtain ⟨hs, hl'⟩ := go.mkOk_val_inj hv
  cases hs
  obtain rfl := go.intoVal_inj hl'
  have : go.ArrayType n e = go.ArrayType n' e'' := ha.symm.trans ha'
  cases this
  rfl

/-- `EqNilAt`: `x == nil` at `x`'s dynamic type `t`, whose underlying type is nilable. -/
theorem wp_reflect_EqNilAt (t : go.GoType) (w : val) (hn : go.IsNilable (underlying t))
```

### `Perennial/Golang/Theory/Reflect.lean`

```lean
/-! ## `FieldRefAt` and `ArraySliceAt` -/

/-- `FieldRefAt` of a non-null pointer to a struct and the index of a non-blank field. -/
theorem wp_FieldRefAt {st : go.GoType} {fs : List go.field_decl} [st ↓u go.StructType fs]
    [hm : go.NotLayoutModelled st]
    {V : Type} [ZeroVal V] [TypeRepr (go.StructType fs) V] (l : Loc) (i : w64)
    (fd : go.field_decl) (hl : l ≠ null) (hi : 0 ≤ sint.Z i) (hfd : fs[sint.nat i]? = some fd)
    (hblank : go.isBlankField (go.fieldDeclName fd) = false) :
    {{ (True : IProp GF) }}
      (ExternalOp reflectExtName "FieldRefAt"
        (Val (PairV #(interface.mkOk (go.PointerType st) #l) #i))) @ s; E
    {{ RET #(interface.mkOk (go.PointerType (go.fieldDeclType fd))
        #(structFieldRef V (go.fieldDeclName fd) l)); True }} := by
  iintro %Φ _ HΦ
  iapply wp_reflect_FieldRefAt st fs l i fd go.is_underlying hm.not_layout_modelled hl hi hfd
    hblank
  inext
  wp_pures
  iapply HΦ
  itrivial

/-- `ArraySliceAt` of a non-null pointer to an array: the slice of all its elements. -/
theorem wp_ArraySliceAt {a e : go.GoType} {n : Int} [a ↓u go.ArrayType n e]
    [hm : go.NotLayoutModelled a] {V : Type}
    [ZeroVal V] [TypeRepr e V] (l : Loc) (hl : l ≠ null) (hn : 0 ≤ n ∧ n < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (ExternalOp reflectExtName "ArraySliceAt" (Val #(interface.mkOk (go.PointerType a) #l)))
        @ s; E
    {{ RET #(interface.mkOk (go.SliceType e) #(slice.mk l (W64 n) (W64 n))); True }} := by
  iintro %Φ _ HΦ
  iapply wp_reflect_ArraySliceAt a e n l go.is_underlying hm.not_layout_modelled hl
  inext
  wp_pures
  have hz : sint.Z (W64 n) = n := word.toInt_ofInt_eq n (by omega)
  have h0 : sint.Z (W64 0) = 0 := rfl
  simp only [h0, hz, Int.le_refl, hn.1, _root_.and_self, ↓reduceIte, go.arrayIndexRef_0,
    show W64 n - W64 0 = W64 n from BitVec.sub_zero _]
  wp_pures
  iapply HΦ
  itrivial
```

### `Perennial/TrustedCode/internal/reflectcore.lean` (the stubs) and `goose/model/overlay/internal/reflectcore/core.go`

```lean
/-- `FieldRefAt(p, i)`: the operation `FieldRefAt`. -/
def FieldRefAt.impl : val :=
  λ: "p" "i", ExternalOp reflectExtName "FieldRefAt" ("p", "i")

/-- `ArraySliceAt(p)`: the operation `ArraySliceAt`. -/
def ArraySliceAt.impl : val :=
  λ: "p", ExternalOp reflectExtName "ArraySliceAt" "p"
```

```go
// FieldRefAt is &(*p).f, a pointer-any to field i of the struct a
// pointer-any p points to.
func FieldRefAt(p any, i int) any {
	panic("reflectcore: primitive stub")
}

// ArraySliceAt is (*p)[:] for a pointer-any p to an array.
func ArraySliceAt(p any) any {
	panic("reflectcore: primitive stub")
}

```

`Perennial/Code/internal/reflectcore.toml`'s `trusted` list named `"FieldRefAt", "ArraySliceAt"`. The harness's Go versions and tests are on `reflect-ext-full/2026-11-28` (paths above).
