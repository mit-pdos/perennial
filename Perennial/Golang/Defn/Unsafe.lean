/-
Package `unsafe`.

`unsafe` is not predeclared: Go programs import it, but it is a package the compiler implements
(it has no Go code), so goose translates its calls as builtins, `FuncResolve «unsafe».<F>` at the
types of their operands (`goose/goose.go`, `maybeHandleSpecialBuiltin`), and `unsafe.Semantics`
below gives them their meaning. `Sizeof`, `Alignof` and `Offsetof` are constants goose evaluates
(it refuses a `Sizeof` that is not one, of a type parameter); the rest is modelled here:

* `unsafe.Pointer`: a pointer with no element type (its zero value, comparison and the
  conversions to and from `*T` and `uintptr`). The type itself is declared in
  `Golang/Defn/Predeclared.lean`, because the closed `IsPredeclared` names it.
* `Add`, `Slice`, `SliceData` and `String`, each a `FuncUnfold` over existing instructions (no
  instruction of the core language is `unsafe`'s own): `Slice` and `String` share `sliceOf`, the
  checks of `runtime.unsafeslice` then a pointer addition (stuck past `maxAddr`) and
  `InternalMakeSlice`.
* `StringData` is not modelled: goose refuses it (a `*byte` into a string's bytes, which the
  model does not keep in memory).

See `docs/design/unsafe-memory.md` and `docs/KNOWN_LIMITATIONS.md` (the `unsafe` entries).
-/
module

public import Perennial.Golang.Defn.Plain
public import Perennial.Golang.Defn.Slice

@[expose] public section

namespace Perennial

namespace «unsafe»
def Add : GoString := go!"unsafe.Add"
def Slice : GoString := go!"unsafe.Slice"
def SliceData : GoString := go!"unsafe.SliceData"
def String : GoString := go!"unsafe.String"

section goose_lang
variable [GooseExts] [GoGlobalContext]

/-- `sliceOf fn elem size p n`, `n` an `int64`: the slice of the `n` elements of `elem` (`size`
bytes each) from `p`, with `runtime.unsafeslice`'s checks; `fn` (`"unsafe.Slice"`,
`"unsafe.String"`) names the caller in the panic messages. Built from existing operations.
Every `Panic` here is the stuck term of the model's run-time panics (`PrimOp0.PanicOp`: it has no
step, so it never unwinds to a `PanicV` that `recover` could catch; only `Raise`, `go.panic`'s,
does; `Perennial/ProgramLogic/PanicStuckTest.lean`):

* `n < 0`: Go panics (`panicunsafeslicelen`), the model is stuck;
* `p` nil: the nil slice for `n = 0`; else Go panics (`panicunsafeslicenilptr`), the model is
  stuck;
* `n > maxAddr / size` (the `Panic` of the third branch), or `p + n·size` past `maxAddr` (the
  pointer addition has no rule outside `[0, maxAddr]`, `is_go_op_pointer_plus`): stuck. Go panics only when `p + n·size` passes
  `2^64`, and returns a slice when it ends in `(maxAddr, 2^64]`, where nothing is allocated; the
  model is less defined than Go in that band (`docs/KNOWN_LIMITATIONS.md`). The division is
  exact integer division, so `n·size` cannot wrap; every plain type has `size ≥ 1`, and at
  `size = 0` (Lean's `x / 0 = 0`) every `n > 0` would be stuck;
* otherwise the slice `{p, n, n}`. As in Go, nothing checks that it lies in an allocation
  (`docs/KNOWN_LIMITATIONS.md`): its elements are accessed through the cells there. -/
def sliceOf (fn : _root_.String) (elem : go.GoType) (size : Nat) : val :=
  λ: "p" "n",
    if: "n" <⟨go.int64⟩ #(W64 0) then Panic (fn ++ ": len out of range")
    else if: "p" =⟨go.PointerType elem⟩ #null then
      (if: "n" =⟨go.int64⟩ #(W64 0) then #slice.nil
       else Panic (fn ++ ": ptr is nil and len is not zero"))
    else if: #(W64 (maxAddr / size)) <⟨go.int64⟩ "n" then Panic (fn ++ ": len out of range")
    else
      ("p" +⟨go.PointerType elem⟩ ("n" *⟨go.int64⟩ #(W64 size))) ;;
      InternalMakeSlice ("p", "n", "n")

end goose_lang

class Semantics [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] : Prop where
  go_zero_val_Pointer : go.TypeReprUnderlying Pointer Loc
  comparable_Pointer : ⟦CheckComparable Pointer, #()⟧ ⤳[under] #()
  go_eq_Pointer : go.IsStrictlyComparable Pointer Loc
  underlying_pointer : unsafe.Pointer ↓u unsafe.Pointer
  convert_pointer_to_unsafe (elem : go.GoType) (l : Loc) :
    ⟦Convert (go.PointerType elem) unsafe.Pointer, #l⟧ ⤳[under] #l
  convert_nil_unsafe_pointer :
    ⟦Convert go.untypedNil «unsafe».Pointer, UntypedNil⟧ ⤳[under] #null
  /-- A view of memory as a plain `*T`: its loads and stores check the cells. A conversion to a
  pointer to a non-plain type has no rule (stuck). -/
  convert_unsafe_to_pointer (elem : go.GoType) (s : Nat) [go.IsPlain elem s] (l : Loc) :
    ⟦Convert «unsafe».Pointer (go.PointerType elem), #l⟧ ⤳[under] #l
  /-- A nil `unsafe.Pointer` converts to the nil pointer of any type. -/
  convert_unsafe_nil_to_pointer (elem : go.GoType) :
    ⟦Convert «unsafe».Pointer (go.PointerType elem), #null⟧ ⤳[under] #null
  /-- `uintptr(p)` of an `unsafe.Pointer` is an arbitrary word: the model does not relate a
  pointer to its address as an integer, and two conversions of one pointer are unrelated (gc's
  stacks move). `unsafe.Pointer(u)` of a `uintptr` has no rule, so it is stuck: a `uintptr` is
  never turned back into the address of an object. -/
  convert_unsafe_to_uintptr (l : Loc) :
    ⟦Convert «unsafe».Pointer go.uintptr, #l⟧ ⤳[under] ArbitraryInt
  /-- `unsafe.Add(p, n)`: no check that the result is in an allocation
  (`docs/KNOWN_LIMITATIONS.md`). -/
  add_unfold (it : go.GoType) [go.IsInteger it] :
    FuncUnfold «unsafe».Add [it]
      (λ: "p" "n", "p" +⟨go.PointerType go.uint8⟩ Convert it go.int64 "n" : val)
  /-- `unsafe.Slice(p, n)` of a plain element type of `s` bytes: `sliceOf` (the checks of
  `runtime.unsafeslice`, stuck where the slice would end past `maxAddr`). A non-plain element
  type has no rule (stuck). -/
  slice_unfold (elem it : go.GoType) (s : Nat) [go.IsPlain elem s] [go.IsInteger it] :
    FuncUnfold «unsafe».Slice [elem, it]
      (λ: "p" "n", sliceOf "unsafe.Slice" elem s "p" (Convert it go.int64 "n") : val)
  /-- `unsafe.SliceData(s)`: `&s[:1][0]` when `cap(s) > 0`, `nil` for a nil slice, and for a
  non-nil slice of capacity 0 a non-nil pointer the spec leaves unspecified. The model picks any
  address in `(0, maxAddr)` (`GoPrealloc`, `go_prealloc_step`), which covers what gc returns:
  `runtime.zerobase` for `make([]T, 0)`, and an address inside the backing array for a
  re-slice such as `b[len(b):]` (gc does not move the pointer past the end, so
  `SliceData(b[4:]) == &b[0]` for `len(b) = cap(b) = 4`). -/
  slice_data_unfold (elem : go.GoType) :
    FuncUnfold «unsafe».SliceData [elem]
      (λ: "s",
         if: #(W64 0) <⟨go.int⟩ InternalSliceCap "s" then
           IndexRef (go.SliceType elem) (GoInstruction.Slice (go.SliceType elem) ("s", #(W64 0), #(W64 1)), #(W64 0))
         else if: "s" =⟨go.SliceType elem⟩ #slice.nil then
           #null
         else
           GoPrealloc #() : val)
  /-- `unsafe.String(p, n)`: the checks of `runtime.unsafestring` (`sliceOf` at `byte`, with
  `unsafe.String`'s panic messages), then the `n` bytes at `p` are made read-only for good (`StartRead` with no
  `FinishRead`, as `strings.Builder.String`'s Go model does) and copied into the string.

  Go's string shares the bytes, so it is immutable only while nothing writes them: after
  `s := unsafe.String(&b[0], 1); b[0] = 'x'`, `s` is `"x"` in gc. In the model the write is
  stuck instead (the model is less defined than Go there, never different), and so is any later
  write to the bytes, even one Go allows once `s` is dead (`docs/KNOWN_LIMITATIONS.md`).
  A call over cells that are not allocated bytes is stuck at its first `StartRead` or load, so
  every string this builds has its bytes in memory (`README.md`, "a string's length"). -/
  string_unfold (it : go.GoType) [go.IsInteger it] :
    FuncUnfold «unsafe».String [it]
      (λ: "p" "n",
         let: "b" := sliceOf "unsafe.String" go.uint8 1 "p" (Convert it go.int64 "n") in
         slice.forRange go.uint8 "b"
           (λ: "i" "_v", do: StartRead (IndexRef (go.SliceType go.uint8) ("b", "i"))) ;;
         Convert (go.SliceType go.uint8) go.string "b" : val)

attribute [instance] Semantics.go_zero_val_Pointer Semantics.comparable_Pointer Semantics.go_eq_Pointer
  Semantics.underlying_pointer Semantics.convert_pointer_to_unsafe
  Semantics.convert_nil_unsafe_pointer Semantics.convert_unsafe_to_pointer
  Semantics.convert_unsafe_nil_to_pointer Semantics.convert_unsafe_to_uintptr
  Semantics.add_unfold Semantics.slice_unfold
  Semantics.slice_data_unfold Semantics.string_unfold
export Semantics (go_zero_val_Pointer comparable_Pointer go_eq_Pointer underlying_pointer convert_pointer_to_unsafe
  convert_nil_unsafe_pointer convert_unsafe_to_pointer convert_unsafe_nil_to_pointer
  convert_unsafe_to_uintptr add_unfold slice_unfold slice_data_unfold
  string_unfold)
end «unsafe»

end Perennial
