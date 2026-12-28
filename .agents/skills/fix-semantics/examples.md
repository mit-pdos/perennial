# Decided cases

Fixes to the Go semantics or goose that the user approved (or rejected), in the
order they were decided. Each records the bug, the fix that was taken, the fix
that would have been worse, and why. These are the calibration examples for
`SKILL.md`: before proposing a fix, find the closest case here and match its
shape. Provisional, agent-labelled examples are in `candidate-examples.md`; a case here
overrides anything there. The commit after a case's title is the one on `lean`
that carries the fix.

Entry format:

```
## Case N — <ACCEPTED|REJECTED>: <title> (<sha>)
**Symptom.** unsound (model more defined than Go) / incomplete (stuck where Go runs) / translation wrong
**Witness.** minimal Go program
**Taken.** the fix, with its cost (goose branches, semantics rules, negative tests, lines)
**Not taken.** the tempting alternative, if any
**Why.** in the user's words where possible
```

## Case 1 — ACCEPTED: string slicing ("StringSemantics: string slicing")

**Symptom.** Incomplete. Goose translated `s[low:high]` on a string to
`Slice go.string`, but the semantics had no rule for it, so it was stuck; seven
library proofs (stringslite, strings.Count/genSplit, bytealg) and a trusted
model needed it.

**Witness.** `s := "hello"; t := s[1:3]` is stuck.

**Taken.** One rule in `Perennial/Golang/Defn/String.lean`, registered with the
other string rules:

```lean
  string_slice (s : GoString) (low high : w64) :
    ⟦Slice go.string, (#s, #low, #high)⟧ ⤳[under]
    (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ s.length then
       #((s.drop (sint.nat low)).take (sint.nat high - sint.nat low))
     else Panic "slice bounds out of range")
```

Cost: 1 semantics rule, 0 goose changes, 0 new proofs edited.

**Why it is the right shape.** It is a sibling of the existing
`slice_slice_step_pure`: the same bounds test (with the length in place of the
capacity), the same stuck `Panic` for out of range (run-time panics are stuck
in this semantics; proofs show they are unreachable), lifted to named string
types by the generic `⤳[under]` rule. No new machinery.

**Not taken.** The original commit (d676d3851) bundled it with an unrelated fix
of `string_index` and wrote docstrings narrating the Go spec. The user: "Avoid
adding bogus comments in the TCB (no narrative comment explaining why that rule
got added; just add it, since it's self-evident that it's reasonable)." The
`string_index` fix (a negative index reads `s[0]`, where Go panics) is a
separate item.

## Case 2 — ACCEPTED: `x[low:]` evaluates `x` once (84edc3ea5)

**Symptom.** Translation wrong (unsound). With the high bound omitted, goose
bound `$s := x` and then translated `x` again inside `len(x)`, so `x` was
evaluated twice.

**Witness.**

```go
var n uint64
f := func() []uint64 { n++; return make([]uint64, 3) }
s := f()[1:] // Go: n == 1; model: n == 2
```

**Taken.** One line in `goose.go` `sliceExpr`: the implicit high bound is
`len($s)`, the value already bound, instead of `len(<x translated again>)`.
Plus one semantics test (`testSliceLowOnlyEvaluatesOnce`), regenerated gold
files and translations. Cost: 1 changed goose line, 0 new branches, 0 semantics
rules.

**Why it is the right shape.** It fixes the translation scheme itself: each
operand is translated once and referred to by name. Nothing depends on what
`x` is.

**Not taken.** The original commit (84edc3ea5) fixed this line together with
two other evaluation-order changes (multiple assignment targets, select send
order) that add `$l<i>`/`$lm<i>`/`$lk<i>` bindings with per-target-kind
branches. Only the one line was taken; the others are separate items. (On
`lean` the line arrived inside 84edc3ea5, with the other two changes.)

## Case 3 — ACCEPTED: `append(b, s...)` with a string ("goose: append(s, x...) converts x to append's slice type (append([]byte, string...))")

**Symptom.** Incomplete. For the Go spec's special form `append([]byte, string...)`,
`go/types` reports the signature `func([]byte, string...)`, so goose bound the
string unchanged and `append_slice` was stuck on it. Blocked
`strings.Builder.WriteString`.

**Witness.** `b := []byte("ab"); b = append(b, "cd"...)` is stuck; also
`func h[S ~[]byte | ~string](b []byte, s S) []byte { return append(b, s...) }`
with `S = string`.

**Taken.** In `callExprPrelude`'s argument loop, every argument of
`append(x, y...)` converts to `append`'s slice type (its first parameter's type)
instead of the parameter type `go/types` reports, under the comment "handle
`append` special case for strings", with a small predicate
`appendWithEllipsis`. For ordinary slices `handleImplicitConversion` emits
nothing (identical underlying types); the string, the untyped constant and a
`~[]byte | ~string` type parameter get `Convert <t> S`, which the existing
`convert_string_to_bytes` / `is_convert_underlying_same` rules give meaning.
Cost: one `if` and one predicate in goose, 0 semantics rules, 0 negative tests.
Semantics tests: string variable, untyped constant, generic both ways,
`append(x, nil...)` on a named slice.

**Not taken** (in the order proposed):
* Annotate every builtin with all its parameter types and add
  `append_string`/`copy_string` rules in Lean. Rejected: "We should not
  annotate every built-in call with all parameter types. The Go spec treats
  the append with string thing as a special case, so let's make it a bit of a
  special case, but implement it in a 'local'/modular way without affecting
  all the other translations."
* A condition written inline in the loop (`call.Ellipsis != NoPos && i == len
  && IsBuiltin && Name == "append"`): "a bad change: I don't like special
  casing like this, because the more differently-handled branches there are in
  the translator, the more potential cases there are that diverge from the
  original Go semantics."
* A separate case in `maybeHandleSpecialBuiltin` re-binding the arguments
  itself: "worse than the first one" (a second copy of argument binding and
  evaluation order).
* A predicate testing for a string argument (`IsString` on the underlying
  type, as 41b3cbd00 did): misses a type parameter whose type set has both
  `[]byte` and `string`; whether a type is a string is known at instantiation,
  in Lean.
* An extra `isSlice` test and an `i == 2` position test: both redundant (the
  conversion is a no-op for slices and for the first argument).

**Why.** The user wanted the special case visible and local: "something more
like `if appendStringSpecialCase() { ... }` inside of callExprPrelude. This is
easy to understand once you've read the Go spec." The final form is one named
condition in the single general path, with no type test, so it composes with
type parameters.

## Case 4 — ACCEPTED: `copy(b, s)` with a string ("goose: copy(dst, src) converts src to dst's type (copy([]byte, string))")

**Symptom.** Incomplete, the same as Case 3: `go/types` reports
`func([]byte, string) int`, so the source string reached `copy_slice` unchanged
and was stuck. Nothing depended on it yet; fixed for symmetry with Case 3.

**Taken.** The same mechanism as Case 3, as its own sibling `if` under
"handle `copy` special case for strings" with a predicate `isCopy`: `copy`'s
source converts to the destination's parameter type. No existing translation
changed; 0 semantics rules. Semantics tests: string variable, untyped
constant, short destination, generic `~[]byte | ~string` both ways.

**Not taken.** Merging the two conditions into one `stringSpecialCase`
predicate. The user chose "the two ifs": each is checkable on its own against
its sentence in the spec.

## Case 5 — ACCEPTED: the bit clear operator `&^` (97da3725e)

**Symptom.** Incomplete. Goose emits `GoOp GoBitClear t` for `x &^ y`, but no
rule gave it a meaning; blocked `time.Time.Add`.

**Taken.** One rule per integer type, a sibling
of `and_<t>` in each of the 11 integer classes,
`bitclear_<t> (v1 v2) : ⟦GoOp GoBitClear go.<t>, (#v1, #v2)⟧ ⤳[under] #(v1 &&& ~~~v2)`.
Cost: 11 one-line rules of one form, 0 goose changes. Semantics test
`testBitClear` (uint64 and a negative int8). `Time.Add` built unchanged.

**Not taken.** One generic rule expanding `&^` to `GoAnd` of `GoComplement`:
fewer lines, but the first `GoOp` rule that expands to other operations
instead of producing a value, and two extra proof steps at every use. Many
rules are fine when they are one row each of an existing per-type table.

## Case 6 — ACCEPTED: `unsafe.Pointer(nil)` (2cb0f7810)

**Symptom.** Incomplete: `Convert go.untypedNil «unsafe».Pointer` had no rule,
so `unsafe.Pointer(nil)` and `p == nil` on an `unsafe.Pointer` were stuck;
blocked `time.AfterFunc` (it passes nil to the runtime's `newTimer`).

**Taken.** One rule, next to the other nil
conversions: `convert_nil_unsafe_pointer : ⟦Convert go.untypedNil
«unsafe».Pointer, UntypedNil⟧ ⤳[under] #null`. Cost: 1 rule. Semantics test
`testUnsafePointerNil`. `unsafe.Pointer` stays opaque: obtainable only from
`*T` or nil, convertible only back to `*T`, no `uintptr` conversions.

**Not taken.** Putting the rule in `«unsafe».Semantics` beside the `*T`
conversions; kept with the nil siblings so all `untypedNil` conversions are in
one list.

## Case 7 — ACCEPTED: init functions are numbered functions ("goose: init functions are ordinary functions init.0, init.1, ... (as gc names them)")

**Symptom.** Incomplete and unsound. `bytealg.toml` trusted `init`, but goose
dropped a non-translated init silently (`case declfilter.Trust: return`), so
`MaxLen` stayed 0; an init neither translated nor trusted was also dropped,
so the model skipped code Go runs.

**Taken.** Each `func init()` is an ordinary function named `init.<k>`, as gc
names them, numbered once when the context is built (`initFuncs(pkg.Syntax)`:
files in order, then source order; `funcDeclName` looks up the index under
"dedup init() names by numbering them"). `initialize'` calls them in order.
Translate/trust/axiomatize apply per name, so an unconfigured init has no
`FuncUnfold` and is stuck. The special init-literal branch in `funcDecl` is
gone. Gold example `inits` (one translated, one trusted init); semantics test
`testInitOrder` (three inits over two files).

**Configs.** `bytealg` trusts `init.0` (where `internal/bytealg` is translated; it
is not on `lean`). `sync` translates `init.0` and `init.1`
and trusts `runtime_registerPoolCleanup` (a runtime linkname with no Go body;
model `λ: "cleanup", #()`). The 11 inits of `runtime`, `os` and `log` stay
stuck: nothing imports those packages, so no proof needs their init.

**Not taken.**
* 20708027d's `init`+`Trust` branch emitting `init.impl`: at most one trusted
  init per package. The user: "the annoying part seems to be that there could
  be multiple init declarations in Go, and one may want only *some* of them to
  have trusted models."
* Numbering in `funcDeclName` on first sight: "It seems sketchy: what if we
  parse funcDecls out of order for some reason in the future?" Numbered once,
  up front, with one slice (no map): "Is there any way to simplify the Go
  code?"
* 13 trivial trusted models for the previously dropped inits: unnecessary
  once the measurement showed no proof depends on them; leaving them stuck
  adds no trust.

## Case 8 — ACCEPTED: a constant call is its constant ("goose: a constant call (unsafe.Sizeof, len of an array, ...) is its constant")

**Symptom.** Incomplete: `unsafe.Sizeof(n)` in sync's `init.1` was refused
("builtin that isn't an ident"), and `constantLiteral` had no `uintptr` case.

**Taken.** In `callExpr`, after conversions: if go/types has the call's
constant value, emit it ("constant call, e.g. unsafe.Sizeof(x) or len of an
array"). This replaces the special case for constant `len`/`cap`; `uintptr`
joins the 64-bit constants. No existing translation changed. Semantics test
`testConstantCalls`.

**Not taken.**
* A trusted model of sync's `init.1`: it is translatable Go.
* Lifting the check into `expr()` (every constant expression a literal):
  "this seems worse because it eliminates the symbolic names, which can make
  proofs easier to carry out." Named constants stay references to their
  definitions.

**Note.** The user does not want a semantics for `uintptr` that could become
unsound once conversions between `unsafe.Pointer` and pointers are allowed;
here a `uintptr` only appears as a constant argument to a trusted runtime
check, and `uintptr` ↔ pointer conversions remain stuck.

## Case 9 — ACCEPTED: a negative index panics ("Go semantics: a negative index panics (string and array index, array index ref)")

**Symptom.** Unsound (more defined than Go). `string_index` and `index_array`
looked up `[sint.nat i]?`; `sint.nat` sends a negative `i` to 0, so `s[-1]`
read `s[0]`. `index_ref_array` tested only `sint.Z i < n`, so `&a[-1]` (and a
store `a[-1] = x`) was an address before the array. Goose converts every
index to `int`, so a `uint64` index of 2^63 or more arrives negative too.

**Witness.** `idx("abc", -1)` and `"abc"[uint64(1<<63)]` panic in Go; the
model gave `'a'`. Likewise `idxArr([3]byte{1,2,3}, -1)`.

**Taken.** The missing `0 ≤ sint.Z i` half of the bounds test, as
`index_ref_slice` has it: `match (if 0 ≤ sint.Z i then s[sint.nat i]? else
none)` for the two lookups, `if 0 ≤ sint.Z i ∧ sint.Z i < n` for the
reference. Cost: 3 rules refined from defined to stuck, 0 new rules, 0 goose
changes; no semantics test (a stuck `Panic` is not observable by a
`test*() bool`). Proofs that index a string discharge the guard with
`rw [if_pos (show 0 ≤ sint.Z i by word)]` (`fmt.Sprintf`, `fmt` SprintfModel,
`math/bits.Len64`, `strings.HasPrefix`, the strings model's
`StringToByteSlice`); `Theory/Array`'s restated instance and
`wp_store_array_loop` follow the rule.

**Bundling.** The user: "Since the array/slice problems are the same logical
issue, fix all of them in one commit." One bug per change means one *logical*
bug: siblings with the same defect go together.

**How it was found.** An isolated agent running this skill from the symptom
of the string case alone proposed the string fix and, unprompted, listed the
two array rules as siblings with the same defect.

## Case 10 — NOT ADOPTED: one `ForRange` instruction for every range loop (not on `lean`)

The design below was signed off and built on a branch (the full build passed),
then not adopted. The user: "Don't do the ForRange design." The cost to
downstream proofs was the deciding factor: every proof of a slice, array or
channel loop changes, because they reason about the loop with `wp_for` over the
helper's counter. The decisions recorded in it (an instruction rather than a
`FuncResolve`, the thunk for the range expression, keeping type dispatch out
of goose) still stand for any later redesign.

**Symptom.** Incomplete. Range over an integer and range over a function were
refused by goose, and so was a range over any type parameter (`.Underlying()`
of a type parameter is its constraint interface, so the type switch in
`rangeStmt` fell through). Also incomplete: a key-only loop over a slice read
every element, which Go does not do ("does not index into the array or slice
itself"), so a race-free Go program had racy reads in the model.

**Witness.** `func Sl[E any, T ~[]E](x T) int { n := 0; for range x { n++ }; return n }`
is refused. `for i := range s` with another goroutine writing `s[i]`.

**Taken.** The type dispatch moved from goose to the semantics, and every kind
goes through one helper:
* a `GoInstruction` `ForRange (t : go.GoType) (n : Nat)`, applied to
  `(thunk, body)`: `t` the Go type of the range expression, `n` the number of
  iteration variables (1 or 2), `thunk` the range expression; goose emits one
  form for every range loop (the five-way type switch is gone), lifted to named
  types and type parameters by `for_range_underlying`;
* a single helper `forRange m it body` that runs a Go iterator `it` with a
  yield function of `m` arguments, with Go's range-over-func checks as stuck
  `Panic`s (a state cell: yield after `false`, after the loop, or from a
  recovered body panic) and a cell for a `return` from the body;
* iterators in Go's iterator shape: `int.all` (also the keys of a slice or an
  array), `slice.all`, `array.all`/`allPtr` (both via `int.all`), `map.all`,
  `chan.all`, and the ranged function itself; `slice.forRange`,
  `chan.forRange`, `map.forRange` and `array.forRange{,Ptr,Index}` are deleted;
* rules: 11 integer rows (one per integer class, Case 5's shape), 4 function
  rows (yield arity 0/1/2 by variable count), slice 2, array 4, map 1, chan 2;
* the range expression is passed as a thunk. Go does not evaluate it when
  `len(x)` is constant and there is at most one variable: the array key-only
  rules do not call it. Goose passes `x` itself only when it has no calls or
  receives and its type is not a type parameter (Go evaluates `range *q` for
  `q *T`, `T [3]int`); otherwise it evaluates `x` first.

Cost: 1 instruction, 1 helper plus two one-line yield adapters, 6 iterators,
24 rules and 1 lifting rule; goose −82 lines net. Proof side:
`Theory/Range.lean` (`wp_forRange`, `wp_range_{int,slice,array,map}`,
`chan.wp_range_chan`, `_frame` variants taking the context via
`iNamedAccu`); nine proofs ported from `wp_for` over the old counter.
`wordCount`'s key-only loop no longer loads `workers[i]`.

**Not taken.**
* Implementing it in goose for type parameters (a core-type analysis): the
  choice depends on what a type is, so it belongs in Lean.
* `FuncResolve go.range [T]`. The user: "In Go, a range statement is NOT
  actually a stand-alone expression, right?" It is an instruction, like
  `SelectStmt`.
* A generic int-or-slice loop: Go rejects it (a type parameter is ranged over
  only if its type set has one underlying type; even `~int | ~int8` fails).
* Passing the element as a thunk: "I meant using a thunk for the range
  expression."
* Keeping maps and arrays on their own helpers: "Also put maps and arrays
  through this single helper."
* Iterators as adapters over the old per-kind loops (two loop layers in the
  trusted base). The user: "Why is there still a chan.forRange separate from a
  Perennial.forRange in the same file?"

**Left out.** Range over strings (no rule: stuck); labeled `break`/`continue`
(goose refuses labeled statements). Proof rules for pointer-to-array and
non-`int` integer ranges and for range-over-func are not written yet (no proof
needs them).

## Case 11 — ACCEPTED: `[]byte("")` is not nil (branch `fix-empty-string-bytes`, not yet on `lean`)

**Symptom.** Unsound. The Go model of the conversion,
`goose/model/strings/convert.go`'s `StringToByteSlice`, appended onto a nil
slice, so for `""` it returned nil; in Go, `[]byte("") != nil`.

**Witness.** `s := ""; return []byte(s) != nil` is true in Go and false in the
model.

**Taken.** One line of the Go model: `a = make([]byte, 0)` before the loop. A
capacity-0 `make` allocates nothing and returns a non-nil pointer, and keeps
`append`'s capacity nondeterministic for longer strings (gc gives 3 or 8 for
`"abc"`). No goose change, no semantics rule; the regenerated translation, one
step in `StringToByteSlice`'s proof, and a semantics test
(`testStringToBytesEmptyNonNil`).

**Not taken.** `make([]byte, 0, len(s))`, which fixes the capacity at `len(s)`
and so is more defined than gc.

**Why.** The smallest change, in the model rather than the rules (Case 7's
shape). Part of the plans for the unsafe memory design
(`docs/design/unsafe-memory-prerequisites.md`, P6), which the user signed off
("P6: ok").

## Case 12 — ACCEPTED: struct tags on unnamed struct types are refused (branch `refuse-anon-struct-tags`, not yet on `lean`)

**Symptom.** Unsound. goose drops struct tags, so two unnamed struct types that
differ only in tags were one type in the model; in Go they are different types
(type identity includes tags), so `any(x) == any(y)`, a type assertion or a type
switch tells them apart.

**Witness.** `any(struct{A int "json:\"a\""}{}) == any(struct{A int "json:\"b\""}{})`
is false in Go and true in the model.

**Taken.** goose refuses a tag on a struct type that is not a defined type
(`glangType`'s `*types.Struct` case; a defined type is compared by name, and
its tags do not matter): 1 goose branch, 1 negative test (`struct_tag_anon`),
no semantics rule. Nothing translated today is refused.

**Not taken.** Modelling tags: a third `FieldDecl` argument (7 match sites in
`PostLang.lean`, 37 in Theory), regenerating every tagged defined type, and a
new conversion rule for conversions between types that differ only in tags.

**Why.** Case 7's shape: refuse rather than model, adding no trust. Part of the
unsafe memory design's prerequisites (`docs/design/unsafe-memory-prerequisites.md`,
P4); the user: "P4: Ok."

## Case 13 — ACCEPTED: float `==` is IEEE equality, and float→integer conversions are arbitrary (branch `fix-floats`, not yet on `lean`)

**Symptom.** Unsound, and incomplete.
- `==` on `float64`/`float32` compared the bits (`IsStrictlyComparable … w64`), so the
  model had `NaN == NaN` and `-0 != +0`; `<` and `>` were `Leb && bits differ`, so the
  model got `-0 < +0` wrong as well. Struct, array and interface `==` inherit the
  element's `==`.
- A conversion from a float to an integer type had no rule (stuck).

**Witness.** `z := 0.0; n := z / z; return n != n` is true in Go and false in the
model.

**Taken.**
- Two uninterpreted functions in `FloatOps`, `float64Eq` and `float32Eq`: `==` is
  `floatNEq`, `<` is `floatNLeb && !floatNEq`, and `>` likewise (2 fields, 6 rules
  edited).
- A predicate `IsInteger` on the integer types (11 constructors), and one rule per float
  type: `T(x)`, for an integer type `T`, is `Convert go.uint64 T ArbitraryInt`, which
  can be any value of `T`. The Go spec leaves an out-of-range conversion to the
  implementation; the user chose "arbitraryint always, as it's simpler and sound" over
  an in-range truncation. (Superseded 2026-12-09 by Case 58: the in-range case is now
  precise, the truncation, once floats had an IEEE 754 model to truncate.)

No goose change; no proof used the old float `==`.

**Not taken.** A float representation of its own (`F64`/`F32`); the user: floats stay
`w64`, "the way int and uint have different ops".

**Why.** P8a and P8d of `docs/design/unsafe-memory-prerequisites.md`.

## Case 14 — ACCEPTED: blank struct fields (branch `fix-blank-fields`, not yet on `lean`)

**Symptom.** Unsound (more defined than Go, and wrong answers). Goose named a
blank field `_` at position `i` `_<i>`, which a Go identifier can spell: the
model gave `struct{ _ int }` and `struct{ _0 int }` the same type, and
`struct{ _1 int; _ int }` a Lean record with a duplicate field (as an unnamed
struct, one address for both fields, so `alloc_struct` reached
`AngelicExit`). The unkeyed struct-literal rule stored each positional element
into its field, blank or not, so a blank field could hold a non-zero value,
and the field-wise `==` and the value-equality map keys compared it; Go's
`==` and map keys ignore blank fields.

**Witness.** For `type B struct{ x int; _ int }`, `B{1, 2} == B{x: 1}` is true
in Go, and a map keyed by `B{1, 2}` finds `B{x: 1}`; the model said false and
missed. `any(struct{ _ int }{}) != any(struct{ _0 int }{})` is true in Go and
false in the model.

**Taken.**
* goose: `fieldName` names a blank field `_#<i>`, which no Go identifier can
  spell (1 line); generated names built from it (the record projection
  `«_#0'»`, the `get_`/`set_` class fields, proofgen's access instances) were
  already quoted. proofgen's own copy of the naming changed the same way, and
  its hypothesis names quote a name that a `'` cannot make an identifier
  (`"«_#0»"`).
* Lean: `go.isBlankField (n : GoString) : Bool := go!"_#".isPrefixOf n`, and
  the unkeyed fold of `composite_literal_struct` skips blank fields
  (`if go.isBlankField field_name then v else ...`). The element is still
  evaluated, since goose binds every element first; a blank field always holds
  its zero value, which makes the existing `==` and map keys right, including
  keys nested in interfaces.
* Cost: 1 goose line, 1 helper, 1 refined rule; 3 semantics tests
  (`testBlankFieldEq`, which also checks the blank element is evaluated,
  `testBlankFieldMapKey`, `testBlankFieldIdentity`). Churn: the regenerated
  std translations (`runtime`, `internal/runtime/{atomic,sys}`, `sync`,
  `sync/atomic`) and 12 proof lines naming `_0'`/`_1'`.

**Not taken.** Skipping blank fields in `go_eq_struct`: map lookup would still
need a key normalisation.

**Left open.** Go also keeps apart unexported field names from different
packages (`struct{ a int }{}` from two packages are different types); the
model has one type. Recorded as an open defect, not part of this fix.

**Why.** The smallest change that makes blank fields an instance of the
existing field scheme: a name Go cannot collide with, and a literal that never
writes them. Part of the plans for the unsafe memory design
(`docs/design/unsafe-memory-prerequisites.md`, P5). The user: "P5: Ok."

## Case 16 — ACCEPTED: a struct or array load or store through `nil` panics (branch `fix-nil-zero-size-access`, not yet on `lean`)

**Symptom.** Unsound. `load_struct`/`store_struct` with no fields and
`load_array`/`store_array` with length 0 reduced to the zero value or `#()` at
`null`, while Go panics on `*p` and `*p = v` for a nil `p` of any type, zero-size
included.

**Witness.** `var p *struct{}; _ = *p` panics in Go ("invalid memory address or nil
pointer dereference") and is defined in the model.

**Taken.** The four rules wrap their result in
`if l = #null then Panic "nil pointer dereference" else …` (outside the arrays'
bounds test). The guard cannot sit once in `load_underlying`/`store_underlying`: two
tagged rules for one instruction must agree (`isGoStep_pure_det`). The primitive
`Read`/`Store` rules are already stuck at `null`. Proofs: every typed points-to
carries `l ≠ null`, which discharges the guard, so only the generic struct/array
load and store lemmas (`Theory/Auto.lean`, `Theory/Array.lean`) gain a step; and
`encoding/binary` keeps `BigEndian`'s points-to in its init state, so the four
`BigEndian` specs take `isPkgInit encoding.binary`, as the `LittleEndian` ones
already did.

**Not taken.** A guard in `load_underlying` (proves `False`, see above).

**Why.** P3 of `docs/design/unsafe-memory-prerequisites.md`; the user: "P3: This
shouldn't change any proofs that do loading/storing with points-tos, right? ... If
so, this is ok."

## Case 15 — ACCEPTED: maps compare keys with Go's `==` (branch `maps-by-go-eq`, not yet on `lean`)

**Symptom.** Unsound for float keys. The map instructions were abstract functions
(`mapLookup`, `mapInsert`, ...) keyed by equality of values, so `NaN` found itself and
`-0`/`+0` were two keys, unlike gc.

**Witness.** `m := map[float64]int{}; m[math.NaN()] = 1; _, ok := m[math.NaN()]` gives
`ok == false` in Go and could be `true` in the model.

**Taken.** A map value is its entries (id, key, value) in insertion order, scanned with
`=⟨key_type⟩`, Go's `==` at the key type: lookup returns the first match, insert
replaces the first match's key and value or appends, delete removes the first match.
Floats need nothing new: `==` at a float type is the uninterpreted `float64Eq`/`float32Eq`
(case 13). `range` reads entries by id (`InternalMapLookupId`), since a `NaN` key does
not find its own entry. An id is a function of the key and the entries (`(k, n)`, least
`n` unused), not of history, so the proofs know every id for value-equality keys and the
`range` specs keep their statements. The abstract map functions leave
`GoSemanticsFunctions`.

Proofs: `ownMap` is unchanged in its statement and specs; it is represented by entries
with distinct keys. `SafeMapKey key_type k` now says `k == k'` is `decide (k = k')` for
every key `k'` the map may hold (`MapKeys.keyOk`: every key, but for `GoInterface`, whose
payload the model does not type: `nil` or a pointer; a proof may give its own instance).

**Not taken.** Making float map keys stuck by type (`IsMapKey`, branch
`fix-float-map-keys`): the user asked "What's wrong with supporting floats for map
operations?" and "We don't need concrete IEEE facts, we already have a floatXXEq
relation. Could we use that to define lookups and inserts?". A per-map counter for ids:
the map points-to forgets which id each key has, so `range` specs whose body writes the
map are unprovable.

**Why.** P8c of `docs/design/unsafe-memory-prerequisites.md`; the user: "Implement this
map plan."

## Case 17 — ACCEPTED: locations are integer addresses, and arrays are allocated (branch `flat-addresses`)

**Symptom.** Incomplete and in the way of the unsafe design. A location was a (block,
offset) pair, so addresses could not be compared or masked as integers (bbolt's alignment
test `uintptr(p) & mask`), and every array allocation (`[n]T` locals, `make` with a
non-zero capacity through `InternalDynamicArrayAlloc`) reached `AngelicExit`, so any
spec of code that allocates an array was vacuous.

**Taken.** `Loc` is `⟨addr : Int⟩` with `null = ⟨0⟩` and `l +ₗ i` integer addition;
`IsFresh σ l` is `0 < l.addr` and no cell at `l`. `make` with capacity 0 points at
`GoPrealloc` (an arbitrary non-null address) instead of `(1, 0) + ArbitraryInt`, which
can be `0` with integer addresses. `alloc_array` allocates as `alloc_struct` does:
`GoPrealloc`, then each element's `GoAlloc`, which must land at `arrayIndexRef`
(`AngelicExit` otherwise), with a length check as in `store_array`. Proofs: the array
instance's allocation is now proved (`wp_alloc_array_loop`).

**Not taken.** The layout table and concrete `structFieldRef`/`arrayIndexRef` (P9b):
the owner, "let's not do P9b and do the bare minimum in R1". Only plain types need
concrete addresses, so R1 adds rules for them from the Go type. Reserving whole
allocation ranges: unneeded, since extra placements only add model executions.

**Why.** P9 and P7a of `docs/design/unsafe-memory-prerequisites.md`; the owner: "Do P9
now here."

## Case 18 — ACCEPTED: a promoted pointer method of a generic struct names the instantiated struct (branch `goose-generic-promoted-ptr`, not yet on `lean`)

**Symptom.** Translation wrong (incomplete: the output does not elaborate). For a generic
struct with an embedded field, the pointer receiver's `MethodUnfold` of a promoted method
built the embedded field's reference as `StructFieldRef <S>.ty`, the generic type
unapplied (`ctx.glangType(t.Obj(), t)` of the origin), so the lemma was ill-typed; the
value receiver's `StructFieldGet` already used `ty`, the type applied to its parameters.
Found by etcd-grove's translation of client-go's workqueue (`delayingType[T]`,
`rateLimitingType[T]`, `TypedBucketRateLimiter[T]`), whose promoted methods had to be
excluded.

**Witness.**

```go
type msEmbedGeneric[T any] struct {
	msPtrRecv // (*msPtrRecv).Set
	msGetter  // interface { Get() uint64 }
	v T
}
// b := &msEmbedGeneric[uint64]{msGetter: msValRecv{x: 3}}; b.Set(4) through
// msSetter, b.Get() through msGetter: Go returns true
```

**Taken.** One line in `lean_types.go`: the struct of the pointer case's
`StructFieldRef` is `glang.VerbatimExpr(ty)`, as in the value case. Plus two semantics
tests (`testMethodSetPromotedGeneric`: an embedded struct and interface;
`testMethodSetPromotedGenericPointer`, added in review: an embedded pointer),
regenerated gold files and the semantics example's translation. Cost: 1 changed goose
line, 0 new branches, 0 semantics rules, 0 negative tests. Non-generic structs print the same (`ty` is the type's name); the
standard library's translations are unchanged (regenerating them with the unfixed and
the fixed goose under one toolchain differs only in the semantics example).

**Why it is the right shape.** Like Case 2: the scheme refers to the value already
computed (`ty`, which the unfold's own header and the value case use) instead of
re-deriving it; nothing depends on what the field is. Signed off by the user as
proposed ("I sign off on it").

## Case 19 — ACCEPTED: range over a string (branch `worktree-range-string`)

**Symptom.** Incomplete. Goose refused `for i, r := range s` on a string (Case 10
left strings out).

**Witness.** `n := 0; for range "héllo" { n++ }` is refused; Go gives `n == 5`.

**Taken.** The per-kind helper scheme of `slice.forRange`/`chan.forRange`, with the
decoding in a Go model, as gc does it (`walk/range.go` lowers the loop to a byte-index
loop calling `runtime.decoderune` for a non-ASCII byte):
* Go model `strings.DecodeRune(s, k) (r, next)` in `goose/model/strings/decode.go`:
  the loop's single-byte test, then Go 1.26's `runtime.decoderune`, copied
  verbatim (its translation is identical to goose's translation of the real
  runtime function; U+FFFD and `k + 1` for invalid UTF-8). The semantics cannot
  call the runtime's own translation, which imports the semantics. The Go test
  checks `DecodeRune` against Go's own `range` on every string of up to 3 bytes,
  the 4-byte sequences around the continuation bytes, and a fuzzer;
* `string.forRange` in `Golang/Defn/String.lean`: a `for:` loop over a byte index
  cell whose iteration decodes, advances the index, then runs `body k r` (the
  index moves before the body, so `continue` needs no post statement);
* goose: a string branch in `rangeStmt`'s `*types.Basic` case and a
  `ForRangeStringExpr` node.

Cost: 1 goose branch, 1 glang node, 1 GooseLang helper, 0 semantics rules, 0
negative tests, a 6-line trusted Go wrapper around a verbatim copy of runtime
code. Semantics tests in
`range_string.go` (ASCII, multibyte, invalid bytes, key-only, value-only, no
variables, `break`/`continue`/`return`, empty, named string type, assignment form,
range expression evaluated once).

**Not taken.** A UTF-8 decoder in Lean behind a semantics rule (not testable
against Go); goose expanding the loop itself (a large goose branch outside the
per-kind scheme); translating `unicode/utf8` (Go's `range` does not use it).

**Left out.** A `~string` type parameter (refused, as for every kind); proof rules
for `string.forRange` and a spec of `DecodeRune` (no proof needs them yet);
`[]rune(s)` and `string(r)`, which could reuse `DecodeRune`.

**Why.** The owner signed off the plan as proposed: "Implement this."

## Case 20 — ACCEPTED: `defer` and `go` pass a call's arguments by parameter (branch `defer-variadic`)

**Symptom.** Translation wrong. `callExprPrelude` binds one `$a<i>` per
parameter of the callee (a variadic call's trailing arguments packed into one
slice, nil if there are none; `f(g())` destructured into `g`'s results).
`callExpr` applied the callee to those names, counted by `getNumParams`, but
`deferStmt` and `goStmt` counted the arguments written in the source.

**Witness.** With `func f(n *uint64, xs ...uint64)`: `defer f(n)` emitted
`$f $a0`, a partial application whose body never ran; `defer f(n, 3, 4)`
emitted `$f $a0 $a1 $a2` with `$a2` unbound; `defer f(g())` passed only `g`'s
first result (for a non-variadic `f` too). The same for `go`.

**Taken.** `callExpr`'s loop moved into a helper `callArgs(call)`, which all
three sites use. Cost: 0 new goose branches, 0 semantics rules, 0 negative
tests, goose −4 lines net. Semantics tests `testDeferVariadic`,
`testGoVariadic`, and `testVariadicCall` / `testVariadicSliceAliases` for plain
variadic calls, which had none. No existing translation changed: a
regeneration with and without the fix differs only in the new tests, and a
scan of the 61 `defer`/`go` sites in `Perennial/Code` (including std, marshal,
primitive and go-liveness, whose sources were not checked out) found no
mismatched call.

**Not taken.** Replacing `len(s.Call.Args)` with `getNumParams` in the two
broken sites: correct, but keeps three copies of the loop, which is how two of
them drifted from the third.

**Left out.** Evaluation order: a call evaluates its arguments before the
function value, where Go orders `getF()(arg())` left to right. The user
declined to fix it and asked that it stop being flagged ("I don't want to
worry about it"): it is now an entry in `docs/KNOWN_LIMITATIONS.md`,
"Evaluation order".

**Why.** Case 2's shape: the call refers to exactly the names the prelude
bound, and `go` is fixed with `defer` as a sibling (Case 9). The user: "Go
ahead and make the fix, as long as all the tests pass and the existing
non-variadic translations are unchanged."

## Case 21 — ACCEPTED: `min`/`max` of a named or type-parameter type (branch `minmax-named`)

**Symptom.** Incomplete, and a wrong translation. Goose found `min`/`max`'s
type by joining the parameter types, starting from the first one's
*underlying* type. For a named integer type the join of `int64` with
`time.Duration` failed ("comparison between non-assignable types"); for a type
parameter the underlying type is its constraint interface, to which `T` is
assignable, so goose emitted `go.min [<interface>, ...]`, stuck at `<`.

**Witness.** `func f(d, e time.Duration) time.Duration { return min(d, e) }` is
refused; `func g[T ~int64 | ~uint64](a, b T) T { return min(a, b) }` is stuck.

**Taken.** go/types reports a non-constant `min`/`max` as `func(T, ..., T) T`
with every argument at the common type (a constant call is already its constant,
Case 8), so the join is gone: the type is the first parameter's, as reported.
Cost: goose −6 lines, 0 branches, 0 semantics rules (`min_unfold`/`max_unfold`
take any type; `<⟨t⟩` lifts to named types by `⤳[under]` and to a type
parameter at instantiation). Semantics tests `testMinMaxNamed` (with an untyped
constant) and `testMinGeneric` (at `uint64` and at a named type), both proved by
`semantics_auto`. No existing translation changed: the std regeneration with the
unfixed and the fixed goose is identical.

**Why it is the right shape.** Case 18's: use the type go/types already
computed instead of re-deriving it; the type-parameter case is the same line
(Case 9), and which type it is is decided in Lean. The user: "Go ahead and then
land it."

**Left out.** `min.impl`/`max.impl` are `LitPoison` for any number of
arguments other than two (`max(d, e, 5)` and `min(d)` translate but are
stuck), and for floats
`if x < y then x else y` disagrees with Go on `NaN` and signed zeros
(`min(-0.0, 0.0)` is `-0.0` in Go). Separate items.

## Case 22 — ACCEPTED: a place with a fresh base is not reported by modelcheck (branch `worktree-modelcheck-fresh-base`)

**Symptom.** Incomplete: goose refused sound code. modelcheck reported every
struct or array copy between two memory places except a whole variable on
either side or two sides with the same base, so `*p = *new(T)` and
`s[0] = *new(T)` (zeroing a slot of a type parameter) were refused.

**Witness.** `func zero[T any](s []T, p *T) { *p = *new(T); s[0] = *new(T) }`.

**Taken.** A third exemption next to `sameBase`: `freshBase` walks a side to
its base with the existing `base` walker and accepts a base that the side
itself allocates (`new(...)`, `make(...)`, a composite literal, `&T{...}`), an
object no other expression can view. Applied at all three sites (`Assign`,
`Range`, `PackageVar`). Cost: one ~20-line helper and one condition per site,
0 goose translation branches, 0 semantics rules. Tests in
`modelcheck/testdata/cases` (`freshBases`, `freshElem`), including pointers
loaded from a fresh object (`*[]*meta{p}[0] = s[0]`), which stay reported.

**Not taken.** First proposal: making `*new(T)` not a place in `isPlace`. The
user: "Can do something that's less 'hard-coded'? ... some sort of check that
walks the entire lhs and rhs expression and OKs expressions that have a good
base (like &T{})".

**Left out.** `*f()` for an `f` returning a fresh pointer (not syntactic); a
range over a fresh array.

**Why.** Reuses the base walker the same-base exemption already trusts, so the
new rule covers every fresh allocation uniformly instead of one expression. The
user: "Implement and land it."

## Case 23 — ACCEPTED: a method's filter name is `T.m`, without type parameters (branch `worktree-funcname-generic-recv`)

**Symptom.** Translation wrong. The body of a method was filtered by
`util.FuncName`, which spelled the receiver with `types.TypeString`
(`queue[T].Pop`), and the method set by `typeName + "." + methodName`
(`queue.Pop`). With `!queue[T].Pop` no `queue.Pop.impl` was emitted but the
method set still wrote `ptr_Pop_unfold … (queue.Pop.impl T)`, an unknown
constant; with `!queue.Pop` the body was translated anyway. An alias receiver
(`type A = T; func (*A) m()`) had the same mismatch (`A.m` against `T.m`).

**Witness.** `type box[T any] struct{ v T }; func (b *box[T]) Set(v T)` with
`translate = ["*", "!box.Set"]`.

**Taken.** `FuncName` unaliases the receiver (and its pointee) and names it
by `Named.Obj().Name()`, as its doc comment (`T.m`) and `funcDecl` already did.
Cost: 0 new goose branches, 0 semantics rules, same line count. Gold example
`filteredmethods` (a trusted and an axiomatized method of a generic type, a
trusted method declared through an alias). No checked-in `.toml` used the
bracketed spelling; Perennial/Code regenerates unchanged.

**Left out.** Nothing: every other filter lookup names a plain type or value.

**Why.** One filter name per declaration, read the same way by every consumer
(as Case 7). The user confirmed that `f[T]` is not part of a name, for
functions (already `f`) or methods, and: "Implement and land it."

## Case 24 — ACCEPTED: a generic type's method set is in its own type parameters (branch `worktree-method-set-receiver-params`)

**Symptom.** Unsound, and incomplete. `method_set` and `ptr_method_set` came from
`types.NewMethodSet` of the generic origin, whose declared methods go/types gives in
the names each receiver binds. `type Typed[t comparable]` with
`func (q *Typed[T]) Add(item T)` wrote `∀ (t : go.GoType), … Signature [T] …`, an
unbound name that does not elaborate; `type P[A, B any]` with `func (P[B, A]) M(x A)`
elaborated to `M : Signature [A]` where Go's method is `M(B)`. Promoted methods were
already substituted. Found by etcd-grove's translation of client-go's workqueue.

**Witness.** `type msRenamed[A, B any] struct{ b B }; func (r msRenamed[B, A]) Get() A`:
`any(msRenamed[uint32, uint64]{}).(interface{ Get() uint64 })` succeeds in Go.

**Taken.** `namedTypeLeanPropClassDecl` rebinds `t` to the type instantiated with
its own type parameters (`types.Instantiate`, inside the existing generic branch),
so every use below (method sets, `Method(i)`, `Underlying()`) is in the
declaration's names; each method set is computed once for the facts and the
unfold loops (it was computed twice; hoisting moved those lines, it saved none).
Cost: 0 new goose branches, 0 semantics rules, 0 negative tests, +6 lines net
(4 the instantiation, 2 a comment). Semantics test
`testMethodSetRenamedParams`. Perennial/Code regenerates unchanged except the
semantics example.

**Not taken.** Instantiating only for the two method-set lines (the first plan):
it left the function with two types, the origin and the instance, and a choice
at every use, the shape of Case 18's bug.

**Left out.** Merging the three loops that collect a type's parameter names
(`namedTypeParams`, `typeDecl`, here): an unrelated refactor.

**Why.** The user asked whether the first plan gave "the simplest ultimate goose
implementation"; the revised one removes the origin from the function instead
of patching its two uses. "Don't do the big refactor. Go ahead and fix."

## Case 25 — ACCEPTED: integers and floats are bytes; integer atomics are byte atomics (branch `worktree-plain-scalar-bytes`)

**Symptom.** Incomplete, for the unsafe memory design (`docs/design/unsafe-memory-rules-plan.md`,
steps 1 and 3, R1, R2 and R5): an integer was one opaque heap cell, so no byte view of a plain
struct could be modelled, and integer atomics had no alignment check (a misaligned
`atomic.LoadUint64` tears in gc).

**Taken.**
- GooseLang: `AllocBytes w` (`w` fresh cells at an address `w` divides) and the byte atomics
  `LoadBytes`/`SwapBytes`/`AddBytes`/`CmpXchgBytes` of width `w`, each stuck unless the address
  is a multiple of `w` and the cells are bytes; `valBytes`/`bytesVal`, little-endian.
- Go rules: `IsPlainScalar` (the 13 integer and float types with their sizes) replaces their
  rows of `IsPredeclared`. Allocation is `AllocBytes`; a load reads the `w` cells one by one and
  decodes them with a new pure instruction `InternalBytesTo w`, which has no rule for a non-byte
  cell; a store reads and decodes the old bytes first (R2's check against overwriting a
  non-byte cell), then writes the new ones.
- TrustedCode: the 20 integer models of `sync/atomic` and the semaphores use the byte atomics.
- Proofs: the typed points-to of `w16`/`w32`/`w64` is the bytes plus `⌜w ∣ l⌝`, which
  allocation provides, so no atomic or semaphore spec changed.
- About 120 trusted lines.

**Not taken.**
- A table of alignments for every type (`go.TypeAlign`) and an axiom on field addresses: the
  owner preferred the alignment check at the integer allocation ("This check for integer
  allocations seems good").
- `GoPrealloc` with an alignment argument, and then a `GoPreallocAligned` instruction (the
  owner's suggestion) with byte-by-byte `Alloc` and `AngelicExit` placement checks: replaced
  by the single primitive `AllocBytes`, fewer lines and no `AngelicExit` (owner: "go ahead").
- Landing R1/R2 before R5: the one-cell atomics would be stuck on byte cells, breaking every
  proof through an atomic or a semaphore.

**Why.** The owner signed off the plan with option (C) for concrete plain addresses (a later
step) and "Go ahead and start implementing the unsafe semantics".

## Case 26 — ACCEPTED: concrete element and field addresses for plain types (branch `worktree-plain-addresses`)

**Symptom.** Incomplete, for the unsafe memory design (R1, plan step 2): element and field
addresses were abstract functions of the Lean type, so nothing related a struct view's
`p.flags` to the byte `buf[8]` it lies over.

**Taken.** Option (C) of `docs/design/unsafe-memory-rules-plan.md`:
- `go.PlainLayout t size align` and `go.PlainFieldOffset` (`Golang/Defn/Plain.lean`), and the
  class `go.PlainSemantics` with two axioms: at `0 < l`, a plain element's address is
  `l + i·size` (`0 ≤ i`) and a plain struct field's is `l + offset`. The existing
  `arrayIndexRef` axioms stay.
- `GoPrealloc`'s address is positive, so a Go-allocated plain struct's base qualifies.
- Proofs: `heapPointsto` carries `0 < l.addr` instead of `l ≠ null`.
- About 90 trusted lines (definitions and two axioms), no goose change.

**Not taken.**
- (A) refining the seven address rules by Go type: the slice points-to is keyed by the Lean
  type, so every slice proof changes (about 66 files).
- (B) the axiom at every address: it contradicts `arrayIndexRef_null_inv` (`l = -8`, `i = 1`).
- A state-interpretation invariant for `0 < l` (the plan's wording): the fact is needed outside
  WP steps, so it is carried by the heap points-to instead.

**Why.** The owner: "Do (c)".

## Case 27 — ACCEPTED: `unsafe` conversions, `uintptr`, `unsafe.Add` and `unsafe.Slice` (branch `worktree-agent-aa70bf40ee9ce37bc`)

**Symptom.** Unsound and incomplete. `(*T)(unsafe.Pointer(p))` was the identity for every `T`,
so a view of byte cells as a pointer, string, bool or map read a malformed value; `uintptr(p)`,
`unsafe.Add` and `unsafe.Slice` were stuck or refused by goose.

**Taken** (`docs/design/unsafe-memory-r3-plan.md`):
- the conversion to `*T` needs `go.IsPlain T` (a class over `PlainLayout`), so it is stuck for
  a non-plain `T`;
- `uintptr(p)` is `ArbitraryInt`;
- `unsafe.Add` is `p + n`, stuck unless the result is in `[0, maxAddr]`, with the heap bounded
  below `maxAddr = 2^47` so that every valid address and allocation end is in that range, where
  gc does not wrap; an allocation that finds no free range loops. Two earlier forms were wrong
  against gc (blind reviews): unbounded addition (`Add(Add(p, MinInt64), MinInt64) == p` in
  Go) and wrapping mod `2^64` (an array view's element address over the wrapped pointer). A first fix,
  stuck outside `[0, 2^64)`, made every target unprovable: an unbounded heap can place an
  object above `2^64`. The owner chose between that, a `w64` address type and a bounded `Int`
  heap: "Let's keep Int but bound the heap.";
- a nil `unsafe.Pointer` converts to the nil pointer of any type; `unsafe.Slice` follows `runtime.unsafeslice`'s panics, through a pure
  instruction `InternalUnsafeSlice` (its `ptr + n·size` overflow check needs the address, which
  a program cannot read). Superseded 2026-12-11 (Upamanyu, on #738): no instruction; a
  `FuncUnfold` over existing operations (`«unsafe».sliceOf`), stuck where the slice would end in
  `(maxAddr, 2^64]` instead of checking `2^64`;
- goose: `unsafe.Add`/`unsafe.Slice` as calls of `«unsafe».Add`/`«unsafe».Slice` at their
  operands' types (about 15 lines);
- `atomic.Pointer[T].Load`/`Swap` as trusted models without the conversion.

**Not taken.**
- A `CheckCells` primitive making `unsafe.Add`/`Slice` stuck outside an allocation (gc's collector
  can crash on such a pointer). The owner: "Let's leave the 'found bad pointer in Go heap' as a
  known limitation. If the real program runs into that problem, it'll be very obvious, so I'm ok
  not modeling that in the semantics, since skipping it will make the semantics for
  unsafe.Add/Slice pure rather than requiring heap accesses."
- Keeping the conversion defined and checking cell shapes on loads: misses interface and map
  puns.

**Why.** Plan signed off 2026-10-29 ("1. ok. 2. ok.").

## Case 28 — ACCEPTED: integer atomics do not check alignment (branch `worktree-unsafememory-proofs`)

**Symptom.** Incomplete for proofs: the integer atomics were stuck unless `w ∣ l`, so the typed
points-to of an integer carried `⌜w ∣ l⌝`, which a view of a plain struct over a `[]byte` (Go
promises it only 1-alignment) cannot have; views could not use the generated struct
points-tos.

**Taken.** The byte atomics and `AllocBytes` drop the alignment premise; the typed points-to of
`w16`/`w32`/`w64` is the bytes. A misaligned atomic is assumed not to tear (a known
limitation, design assumption A5). `testMisalignedAtomic` leaves the acceptance tests: under
A5 it is provable, but it is an example of where the semantics is unsound, not of what to
prove (owner: "We should not reason about code with misaligned atomics"); it is the example
of the known limitation instead. Trusted: 6 premises removed.

**Not taken.**
- A separate view points-to for byte memory, keeping alignment in the typed points-to.
- Alignment out of the typed points-to with an aligned-integer predicate for atomics, given
  by an alternate allocation lemma and carried by every atomic and synchronization spec.
- Atomics left undefined on byte memory: all integers are byte memory, so the logic would still
  need a predicate for atomic-capable memory.

**Why.** bbolt's views never use atomics, and its atomics are all on Go-allocated fields. The
owner: "Let's do this and document this as a known limitation of the unsafe memory semantics".


## Case 29 — ACCEPTED: slicing a pointer to an array (branch `worktree-goose-array-ptr-slice`)

**Symptom.** Incomplete: goose emitted `Slice (PointerType (ArrayType n t))` and
`go.len [PointerType …]` for `p[lo:hi]` with `p` a pointer to an array, and neither has a rule
(`testMetaChecksum`'s `(*[56]byte)(unsafe.Pointer(m))[:]`).

**Taken.** goose desugars it as the Go spec defines it, `(*p)[lo:hi]`: the array slice with `p`
as the array's address and the array's length as the default high bound. No semantics change.
Slicing through a nil `p` inherits the array slice's missing nil check (the deferred P2
defect).

**Not taken.** A `Slice` rule for pointer-to-array types: a second rule for what is one
operation in Go.

**Why.** The owner: "Make the addition to the translator (it's basically desugaring)".

## Case 30 — ACCEPTED: unnamed struct types get one generated structure each, option (a) (branch `anon-struct`)

**Symptom.** Incomplete. goose refused an unnamed struct type with fields wherever it needed a
Lean type for its values ("Anonymous structs with fields are not supported"), and a field
selection on an addressable one ("unsupported: anonymous struct", `fieldAddrSelection`: only a
defined type had a `structTypeInfo`); `translate_types` kept every defined type with such a field
axiomatized. The semantics already had the type, `go.StructType fds` (composite literals,
`StructFieldGet`/`Set`, `==`). It blocked `sync.OnceValue`/`OnceFunc`, which keep their state in
`d := struct{f; once; valid; p; result}{f: f}`, captured by the returned closure.

**Witness.** `d := struct{ f int; valid bool }{f: 3}; return d.f` (goose: unsupported).

**Taken.** The named struct scheme, without the `go.Named`: each unnamed struct type with fields
that a package's translation mentions gets a structure `«struct#<h>»` (`<h>`: 8 hex digits of the
SHA-256 of the type as Go prints it, packages by path), parameterized by the type parameters it
mentions; its `fields`/`fieldsUnsealed`/`equals_unfold_`, `«struct#<h>».underlying :=
go.StructType fields` (the translation's go.GoType for the type), and a `TypeAssumptions` class
(`type_repr` and the field steps, the named type's minus `underlying` and the method sets) in the
package's `Assumptions`; proofgen gives it the named type's typed points-to and access instances.
The field selection takes the unnamed type like a defined one. Costs: 1 goose branch in
`glangType`, 1 in `toLeanType`, 1 in `getStructInfo` (and `fieldAddrSelection`'s refusal gone),
the declarations emitted per type (`anon_structs.go`, reusing the named type's helpers), 1 proofgen
branch; `autotypes`' by-value refusal replaced by Case 12's tag refusal. No semantics rule, no
negative test. Regenerated: `runtime` and `testing` (their defined types with unnamed-struct
fields are now translated), the semantics tests (`anon_structs.go`, five proved by
`semantics_auto`).
- *Naming*: a function of the type alone, so every occurrence in a package names one structure
  whatever the declaration order, and proofgen (which reads goose's list, `goose.AnonStructs`)
  names it alike; `#` is in no Go identifier.
- *Across packages*: each package has its own structure for the type, and the same go.GoType
  (structural), which is what keeps Go's type identity right; two packages exchanging such a
  value see two Lean records of the same type, as two defined types with one underlying type do.
- *Order*: the types' field lists come before the package's aliases (an alias may denote one; in
  a field list a same-package alias is written as what it denotes), the structures before the
  first defined type whose values contain them.
- *Untranslatable fields* (follow-up, branch `anon-struct-axiomatize`): an unnamed struct type
  whose fields goose cannot give Lean types (a type of a package the translation does not import,
  as `translate_types` decides for a defined type: `util.ValueTypeReasons`) gets an axiomatized
  structure (`axiom «struct#<h>» : Type`, its zero value, `type_repr` only), as a defined type
  goose cannot translate; found by etcd-grove's protobuf-go `protoreflect`, whose unnamed struct
  embeds `internal/pragma.NoUnkeyedLiterals`, a package it does not import.
- Left out: method sets of unnamed structs with embedded fields (no promoted-method facts, as
  before); unexported field names are not package-qualified in `FieldDecl` (an existing defect of
  every unnamed struct type, unrelated to this change).

**Not taken.** (b) one generic `TypeReprUnderlying (go.StructType fds) V` in Perennial, `V` a
nested product of the fields' types: nothing generated, but proofs about tuples instead of named
fields, and a new instance scheme next to the named one.

**Why.** The owner chose (a), the existing named-struct scheme ("Do (a)").

## Case 31 — ACCEPTED: field selection through a type alias of a struct (branch `goose-unalias`)

**Symptom.** Translation refused where Go runs (incomplete). `getStructInfo` matched
`*types.Named` (and a pointer to one) without unaliasing, so a selector on a value whose
type is an alias of a struct type (`*types.Alias`, the default since Go 1.23) was rejected
by `fieldAddrSelection`. Kubernetes' apiserver hits it at `clientv3.Event = mvccpb.Event`
(etcd-grove, `notes/k8s-compactor-plan.md`, Q1 (b)).

**Witness.** `type S struct{ x uint64 }; type A = S; func f(a A) uint64 { return a.x }`, and
the same through `p *A` and `type P = *S`: Go returns the field; goose stops with an unsupported selector.

**Taken.** `types.Unalias` on the type before the pointer test and on the pointer's
element, in `getStructInfo` (two lines; no new goose branch, no semantics rule, no negative
test). Both selector translations go through `getStructInfo`; the other `*types.Named`
matches already unalias or handle declared names. The translation is the aliased struct's
`StructFieldRef S.ty` (the alias's type is `@[reducible]`, `A.ty := S.ty`). Tests: the
unittest gold file (a value, a pointer to an alias, an alias of a pointer), a semantics test
(`testStructFieldThroughAlias`, proved by `semantics_auto`). Regenerating the standard
library and models with and without the change gives identical output; only goose's own
examples change.

**Not taken.** Nothing tempting: a separate `*types.Alias` case in each selector caller
would duplicate the lookup.

**Why.** Same shape as Case 23 (`FuncName` unaliases a method's receiver): an alias is
its target, so the lookup unaliases first. The user signed off on the plan as proposed
("G1 approved", 2026-11-04).

## Case 32 — ACCEPTED: a constant of an imported package is its value (branch `goose-pkgconst`)

**Symptom.** Translation incomplete where Go runs. `selectorExpr` emitted a package-qualified
constant (`runtime.GOOS`) as a reference to the other package's declaration, so the translation
needed that package: for a names-only package (`runtime`) the name is an opaque `axiom GOOS : val`,
and importing it runs its initializer (95 opaque initializers). `os`'s `init.0` (`if runtime.GOOS
== "windows" { return }; Args = runtime_args()`) could not be translated (etcd-grove,
`notes/perennial-changes.md`, P4).

**Witness.** `func IsWindows() bool { return runtime.GOOS == "windows" }` with `runtime` not
imported by the configuration: goose emitted `Val _root_.Perennial.runtime.GOOS`.

**Taken.** In `selectorExpr`, a `*types.Const` of another package is `constantLiteral(e)`: the
value go/types records for the expression at its type, the path every constant expression and
literal already takes. `constantLiteral` converts an integer-valued constant to an integer before
emitting it at an integer type. Test: `filteredimport`'s `IsWindows` and `DepConsts` (a typed, an
untyped and a named-typed constant of a package the configuration does not import). Regenerated:
`strconv` (`internal/strconv`'s error codes), `sync` (`internal/race.Enabled`, `false` in the
non-race build goose translates), `goose-lang/std` (`math.MaxInt`, `MinInt`, `time.Millisecond`),
the channel examples (`time.Millisecond`, `Second`).

**Not taken.** Translating `runtime`'s initializer for one comparison. Folding own-package
constants too: they are already definitions with their values, unchanged.

**Why.** A constant is a value fixed at compile time (the build goose translates already fixes
`GOOS` by build tags); the user: "Do the translator change" (2026-11-04).

## Case 33 — ACCEPTED: `os`'s remaining initializers: `syscall`'s `init` a no-op, the standard streams not translated (branch `os-init-final`)

**Symptom.** Incomplete: `os`'s initializer called opaque `X.init`s (etcd-grove's
`os.opaqueInitsOk`, `initFuncsOk`, `Stderr_init` axioms) for `Interrupt`/`Kill` (`syscall`'s
types), internal/poll's variables, the standard streams and `init.0`. Translating them reaches
`syscall`'s and `internal/poll`'s initializers, and `NewFile`.

**Taken** (the user's decisions, 2026-11-04, etcd-grove `notes/perennial-changes.md` P1-P4):
* `syscall`, `internal/poll` and `internal/syscall/unix` translate their variable initializers
  (and the constants they use); each initializer is proved (`isPkgInit`: `True`, and for
  internal/poll the cells of `ErrNoDeadline`/`ErrDeadlineExceeded`, which `os` copies).
* `syscall`'s `init.0` (`rlimit.go`: raises RLIMIT_NOFILE through the raw `prlimit` system call)
  is a trusted no-op. The user: "P1: (ii)": the changed limit is observable only by `exec`,
  `Getrlimit` or running out of descriptors, none of which Perennial models.
* `runtime_envs` and `os.runtime_args` (linknames with no Go body) return an arbitrary
  `[]string` (`syscall.arbitraryStrings`, the `fmt.arbitraryString` scheme).
* `os.Stdin`/`Stdout` initializers are trusted no-ops (the variables are not allocated: any use
  is stuck); `Stderr`'s allocates the variable and stores a fresh pointer to an untyped cell (a
  non-nil `*File` whose `File` cannot be read), because initializers that only store
  `os.Stderr` (raft's `defaultLogger`) must be provable. The user: "I don't want to reason about
  any of that. What about a trusted model that does nothing? This is conservative because it
  leaves Stdin, Stdout, Stderr as undefined, so any code relying on it will be unprovable. I do
  not want to follow the rule 'translatable => *must* verify' in this case."
* `os.init.0` is translated (`runtime.GOOS` is a value since Case 32).

**Not taken.** A model of the raw system call writing an arbitrary `Rlimit` through an integer
address (P1 (i)); translating `NewFile` with models of `Fcntl`, the poller linknames and a
`SetFinalizer` that may run the finalizer (P3 (ii)).

**Why.** R2 would require translating `NewFile`; the user overrode it for the standard streams:
a model less defined than Go (stuck where Go runs) is sound, and here it costs nothing the
proofs need. The `init.0` no-op is faithful for every program Perennial can express.

## Case 34 — ACCEPTED: the runtime's timers keep their state in a cell only the model allocates; `newTimerMade` and the timer/ticker axioms removed (branch `worktree-timer-runtime-cell`)

**Symptom.** Unsound model, then worse trust. The models of `NewTicker`, `Ticker.Stop` and
`Ticker.Reset` (and before them a translated `Timer.Stop` over a `stopTimer` stub) read only
`initTimer`/`initTicker`, so on a copy (`u := new(time.Ticker); *u = *t`) they returned where Go
crashes (go1.27.3: `u.Reset(time.Second)` dies with "fatal error: unlock of unlocked lock"; the
runtime's timer state after the header is not copied). `isFuncTimer` (`initTimer ↦□ true`) had
the same hole for `AfterFunc` timers. cf98e5f15 (timers) and 432c32f (tickers) "fixed" this by
deleting the models, stating the six specs as axioms, and adding
`opaque newTimerMade (t : Loc) : IProp GF := iprop(False)` as an unforgeable token that only the
axioms hand out. An earlier fix (82c53dd53, proving the timer specs over models) was dropped
in the merge f58cb0a26, which took cf98e5f15's side of the conflict whole.

**Witness.** `t := time.NewTicker(time.Second); u := new(time.Ticker); *u = *t; u.Reset(time.Second)`.

**Taken.** Go's runtime allocates a timer as `runtime.timeTimer`: the `Timer`/`Ticker` header
followed by the embedded `timer`. The model keeps that state as one cell at
`structFieldRef time.Timer "timer" t` (`runtimeTimerRef`; Go's `Timer` has no field `timer`, so
goose never emits that address and no program allocation creates the cell), allocated by
`runtimeTimerAlloc` with the `alloc_struct`/`GlobalAlloc` scheme (`GoAlloc`, `AngelicExit` unless
it landed there). The models of the runtime's `newTimer` and of `NewTimer`/`NewTicker` allocate
it; the new models of `stopTimer`/`resetTimer` load it, so they are stuck on a copy. `Timer.Stop`
and `Timer.Reset` are translated; `NewTimer`, `NewTicker` (channel capacity 0 or 1: the runtime
makes timer channels synchronous) and `Ticker.Stop`/`Ticker.Reset` (`(*Timer)(unsafe.Pointer(t))`
is stuck, `Timer` is not plain) are hand-written. The cell holds what the timer does when it
fires (`func()`): `newTimer` stores the call of `f`, `NewTimer`/`NewTicker` a no-op (their
goroutines send forever), and `resetTimer` forks it once more, as Go's runtime fires a reset
timer again; the blind review found that without this an `AfterFunc` timer's `Reset` never ran
`f` again (`t := time.AfterFunc(0, f); <-ch; t.Reset(0)`: Go runs `f` twice). The token is the
points-to of the cell, in `isTimer`/`isTicker` (holding the no-op) and `isFuncTimer` (any
firing). All six specs are proved. `After`'s channel also gets capacity 0 or 1 (the same
`asynctimerchan` defect as `NewTicker`'s). Trust: −1 opaque, −6 axioms; +6 models and a
helper; no goose or semantics change.

**Not taken.** Naming `runtime.timeTimer` itself: `time` does not import `runtime`, and
`runtime.Assumptions` would join every time spec and its clients. Modelling the runtime's timer
set as a package-level registry: global state, a lock and ghost state for what a points-to gives.

**Why.** The user: the axioms over an opaque `False` were "an obviously unsound axiom into the
tcb", "I'd rather not introduce iris axioms here", and "make sure that future agents know that
the prior changes that introduced those axioms were bad, and we should avoid those kind of
changes in the future". cf98e5f15 and 432c32f are rejected precedent: when a model is more
defined than Go, make it stuck where Go fails by modelling the state Go depends on; never
delete the model in favour of axioms, and never mint a token as an `opaque` proposition whose
meaning only axioms fix (review-trusted R10). Plan signed off 2026-11-04 ("Make it so.").

## Case 35 — ACCEPTED: a type-switch case listing several types tests the last one (branch `goose-typeswitch-multi`)

**Symptom.** Translation wrong (unsound). `typeSwitchStmt` built a multi-type case's condition with
`for i := range c.List[1:] { ... getCond(i) ... }`: `i` runs `0 .. n-2`, so `case T1, ..., Tn:` tested
`T1` twice and never `Tn`, and a `Tn` value skipped the case's body. At `lean`, `multiTypeSwitch`'s
gold was `int || int`, and `context.value`'s `case backgroundCtx, todoCtx:` was `backgroundCtx` twice
(harmless there: a `todoCtx` reached `default`, `emptyCtx.Value`, `nil`).

**Witness.**

```go
func lastPanics(x any) int {
	switch x.(type) {
	case int, string:
		panic("int or string")
	default:
		return 0
	}
}
// lastPanics("s"): Go panics; the model returned 0.
```

**Taken.** One line in `goose.go`: `getCond(i + 1)`. Plus a semantics test
(`testTypeSwitchLastType`, proved by `semantics_auto`), a unittest gold function
(`multiTypeSwitchLast`, whose last listed type takes a different branch), regenerated gold, and the
two re-translated bodies (`context.value`, the goose unittest). `unittest.multiTypeSwitch.wp_proof`
gains the `string` branch. Cost: 1 changed goose line, 0 new branches, 0 semantics rules. The plan:
`docs/design/goose-typeswitch-multi.md`.

**Why it is the right shape.** As in Case 2: one wrong line in an existing translation scheme ("the
case is taken if `y` asserts to any listed type"), fixed in place. Siblings checked: the expression
switch indexes its cases from 1 correctly; no other loop over `X[1:]` uses its index into `X`.

**Sign-off.** The user signed off the plan as written (2026-11-08, relayed by etcd-grove-81). Found by
etcd-grove while writing the `ctx-value` design.

## Case 36 — ACCEPTED: `TypeAssertUnderlying2` reads `string` underlying types too (branch `sprintf-named-string`)

**Symptom.** Incomplete. `TypeAssertUnderlying2 t` (`reflect.ValueOf(x)` read at `t`'s kind, used
only by the model of `fmt.Sprintf`) had a step rule only for an integer underlying type
(`[IsInteger t_under]`), so the model could not read the string a value of a named string type
holds, and `Sprintf("%v", types.UID(s))` was arbitrary where Go gives `s`.

**Witness.** `type UID string; fmt.Sprintf("%v", UID("a"))` is `"a"` in Go; the model's output
was arbitrary (no rule to read the value at `go.string`).

**Taken.** The rule's premise `[IsInteger t_under]` becomes `[IsIntegerOrString t_under]`, a class
inductive with the integer types and `string` (no new rule: the same rule at one more underlying
type). In the model, a helper `strArg` (goose's translation of Go: no `Format`/`String`/`Error`
method, then `underlyingAs[string]`, edited to the instruction, as `namedIntArg`), called by
`formatArg` for `%s` and `%v`. Cost: 0 goose branches, 0 new rules, 1 widened premise, about 90
lines of translated model. The restriction to integer types (struct field names differ between
Lean and Go) does not apply to `string`, a predeclared type.

**Not taken.** A `reflect` model (`ValueOf`, `Kind`, `String`): a larger trusted surface for the
same fact, as in the integer case.

**Why.** The user approved extending the rule to string underlying types (2026-11-17, relayed by
etcd-grove-03), so that method-less named string types (`types.UID`) format as Go formats them; a
type with a formatting method stays arbitrary (the model calls no methods).

## Case 37 — ACCEPTED: a SHA-256 extension; collision freedom an opt-in hypothesis over the hash step (branch `sha256-ext`)

**Symptom.** Incomplete. `crypto/sha256` was not translated; a client (dsverify's SwiftPaxos
harness) axiomatized an ideal hash (`is_hash`, `is_hash_inj`, `Sum256`'s spec), an axiom that
removed the runs with a collision without saying so in any statement.

**Witness.** `sha256.Sum256(b)` is stuck (names only).

**Taken.** An extension over the `Ext.lean` scheme, `sha256Ext ok` (`GooseLang/Ext/Sha256`): global
state the inputs hashed so far with their hashes; one operation `Sum` on a string, whose hash is
an opaque function `sha256Hash` (32 bytes); the step records and returns the hash if the run's
filter `ok` allows it, else `AngelicExit`. `Sum256` is a trusted model (convert the slice to a
string, call the primitive); `init.0` a trusted no-op (it only registers with the untranslated
`crypto`). `Sha256NoCollision ok` (a pure `Prop` over the filter, one unfolding: the step never
returns for an input a hash recorded for a different input) is a hypothesis of `is_hash_inj` only;
with `sha256NoFilter` the model removes nothing. Cost: 0 goose branches, 1 extension (1 step
relation, 1 operation), 2 trusted bodies, about 90 trusted lines.

**Not taken.** (1) The ideal hash in the semantics unconditionally (a model assumption that is
reachable: R3 BLOCK). (2) A boolean flag `noCollision` in the extension (or its state), with
`Sha256NoCollision := noCollision = true` or a ghost token: the assumption's meaning would live
in the step's code, not in the hypothesis an auditor reads.

**Why.** The user wants the assumption: "I definitely want to make this assumption for the hash
semantics. Is there a way we can set it up so non-collision requires an extra assumption?";
"our top-level theorem for swiftpaxos should have an explicit assumption about this; I want it
to be as easy to audit this assumption as possible; I'd even be ok with exposing more details of
the hash transition relation so that Sha256NoCollision could *directly* constrain the transition
relation to avoid collisions"; "(noCollision = true might be a bit annoying to audit in
comparison)" (2026-11-19, relayed by the coordinator of the dsverify axiom audit).

## Case 38 — ACCEPTED: delete and clear on nil maps

**Symptom.** Incomplete. The delete builtin read the map through nil after
checking its key. Clear tried to store the empty map through nil.

**Witness.** With `var m map[any]int`, both `delete(m, 42)` and `clear(m)`
return and leave the map nil. `delete(m, []int{1})` still panics.

**Taken.** The existing builtin definitions test the map for nil using its
underlying map type, as length and lookup already do. Delete checks the key
before the nil test. The non-nil operations keep their existing bodies.
Cost: two nil tests in existing definitions, zero new semantic rules, zero
translator changes.

**Decision.** “Yes, fix nil-map semantics.” (2026-11-20)

## Case 39 — ACCEPTED: `string(b)` of a byte is the UTF-8 encoding of the code point `b` (branch `untyped-rune`)

**Symptom.** Unsound. `convert_byte_to_string` stepped `string(c)` of a `byte` to the one byte
`[c]`; Go gives the UTF-8 encoding of the code point `c`, two bytes from `0x80` on
(`string(byte(200)) == "\xc3\x88"`). The rule's only user was the Go model `ByteSliceToString`
(`s = s + string(c)` over the slice), which is not `string(a)` when run as Go, so the model was
more defined than its own Go text.

**Witness.** `var c byte = 200; len(string(c)) == 2` is true in Go; the rule proved it false.

**Taken.** A pure `go.runeString (v : Int) : GoString` (Go's `string(v)` of an integer: the UTF-8
encoding of `v` if it is a valid code point, else that of U+FFFD, through Lean's `String.utf8EncodeChar`, which the kernel evaluates);
`convert_byte_to_string` steps to `#(go.runeString (uint.Z c))`. `ByteSliceToString` is rewritten
as real Go that means `string(a)`: it appends `byteStrings[int(c):int(c)+1]` of a 256-byte constant
table; `convert_test.go` checks it against `string(a)` on every byte, and the semantics test
`testByteToString` checks `string(byte)` in Go and in the model (proved). Cost: 1 definition, 1 rule
changed, 0 goose branches; the model's text changes. Evidence: `go.runeString` agrees with Go's
`string(int64)` on every value in `[-16, 0x110010)` and at ±2^31, ±2^63, ±2^70 (one FNV hash of
the encodings, compiled Lean vs Go 1.26).

**Not taken.** Keeping `ByteSliceToString`'s text and the one-byte rule (a model whose Go text
does not mean what it is trusted for).

**Why.** Signed off by the user, 2026-11-21 (relayed by the coordinator etcd-grove-03), as the
first of two items, before Case 40.

## Case 40 — ACCEPTED: goose folds constant expressions of untyped runes; `string(v)` of an untyped integer constant (branch `untyped-rune`)

**Symptom.** Incomplete. Goose folded binary expressions whose operands join to an untyped int or
string constant (`constantLiteral`) but not to an untyped rune, so `sep == '/'` or `'a' + 'b'` became
run-time `GoOp … go.untypedRune` operations with no rule; and `string(sep)` of an untyped rune
constant (`Convert go.untypedRune go.string`, which goose emits for a conversion of a constant) had
no rule. Go evaluates both at compile time.

**Witness.** `const sep = '/'; sep == '/'` and `string(sep) == "/"` are stuck.

**Taken.** `types.UntypedRune` joins `UntypedInt`/`UntypedString` in `binExpr`'s folding case (one
token), and `UntypedIntSemantics` gains `convert_untyped_int_to_string (v : Int) : ⟦Convert
go.untypedInt go.string, #v⟧ ⤳[under] #(go.runeString v)` (`go.untypedRune` is `go.untypedInt`),
a sibling of the integer conversions, reusing Case 39's `go.runeString`. Semantics test
`testUntypedRuneConst` (proved). Cost: 1 goose case label, 1 rule; three range-string tests' gold
now holds the folded sums.

**Not taken.** A hypothesis class of rune steps in the client (`UntypedRuneSemantics` of
etcd-grove's WAL proofs: equality, and `string(c)` only for ASCII `c`), which put an unreviewed class
into closed statements.

**Why.** Signed off by the user, 2026-11-21 (relayed by the coordinator etcd-grove-03), after Case 39.

## Case 41 — ACCEPTED: every type alias has a reducible descriptor (branch `goose-alias-ty`)

**Symptom.** Translation incomplete, and a misnamed declaration. Only an alias the configuration
translates got its descriptor (`@[reducible] def A.ty := <target>`); an axiomatized one was
`opaque A : go.GoType` (a name nothing refers to: references are `A.ty`), a trusted one nothing.
So `autotypes` refused every struct type with a field of another package's alias ("we do not know
if the alias is translated in its package"), and `typeNameable` spelled out such aliases in
signatures. Kubernetes' and protobuf's structs hit it (etcd-grove, closed PR #646).

**Witness.** `package dep; type L = dep2.Y` axiomatized; `type S struct{ p *dep.L }` in another
package: axiomatized by `translate_types` although Go needs nothing from dep's configuration.

**Taken.** An alias denotes its target, so there is nothing to hide: `typeDecl` emits `A.ty`
(reducible, `types.Unalias` of the alias, with its type parameters) for every alias whatever the
action, the target written with the types the package cannot name spelled out (`go.Named
"<path>.<Name>" args`, as in signatures) and same-package aliases as what they denote (aliases are
declared in source order; the flag of unnamed struct fields, renamed `beforeAliases`). When goose
cannot translate the target (a tagged unnamed struct) an untranslated alias's `A.ty` is opaque,
as an untranslatable named type's underlying. `autotypes` drops its alias decisions, the
cross-package refusal and the same-package alias ordering, and checks an alias's target only
where the Lean value type is needed. Regenerated: runtime (14 `opaque` aliases become `A.ty`, and
13 structs with fields like `*_type` are now translated), reflect (8 `opaque` aliases). Test `xpkgalias`
(translated, axiomatized, trusted, generic, later and cross-package alias-of-alias aliases; an
opaque one) with `rfl` checks in Perennial/Proof.

**Not taken.** PR #646: read the dependency's configuration to learn whether it translates the
alias (configuration coupling between packages, for a fact Go fixes).

**Why.** Approved by the owner (upamanyus) directly, 2026-11-22: "every type alias always gets a
reducible descriptor A.ty defined as its target, regardless of the package's config action".

## Case 42 — ACCEPTED: labeled `break`/`continue`: `breakTo`/`continueTo` outcomes caught by `catchLabel` (branch `goose-labels`)

**Symptom.** Incomplete. Goose refused every labeled statement (`statement *ast.LabeledStmt`), so
`break L`/`continue L` had no translation; `fmt`'s `doPrintf` (`continue formatLoop` from a
`switch` in a `switch` in an inner `for`, `break simpleFormat` from a `switch`) blocked the real
`fmt` (#671).

**Witness.** `L: for i { for j { switch { case j==1: continue L; case i==2: break L } } }` (Go:
`[0 10]`); `continueFromNestedSwitch` and `miniPrintf` in `semantics/labels.go`.

**Taken.** Three GooseLang definitions in `Defn/Loop.lean`, siblings of `doBreak`/`catchBreak`:
`doBreakTo := λ: "l", (#"breakTo", "l")`, `doContinueTo := λ: "l", (#"continueTo", "l")`, and
`catchLabel l b`, which turns `breakTo l` into `break`, `continueTo l` into `continue` and passes
anything else on. No step rule, and `doFor`, the range helpers, `map.forRange`, `func.forRange`,
`catchBreak` and `exceptionSeq` are unchanged: they already pass on any outcome that is not
`execute`/`continue`/`break`, as they do `return`. Goose: `break L`/`continue L` become
`doBreakTo #"L"`/`doContinueTo #"L"`; a labeled `for` or `range` has its body (inside the body
thunk, so `continue L` runs the post statement and the loop-variable copy) wrapped in
`catchLabel #"L"`; a labeled `switch`, type switch or `select` becomes `catchBreak (catchLabel
#"L" s)`; `goto` and a label on any other statement stay refused (`unsupported`; negative tests
`goto_stmt`, `label_block`). Unlabeled `break`/`continue` translate byte-for-byte as before (every other
gold file and the regenerated std-lib/model output unchanged). Proof side: `forPostcondition`,
`forRangePostcondition` and `forMapPostcondition` gain a "labeled outcome" disjunct
(`wp_for_post_labeled`), with `PureWp` instances for `doBreakTo`/`doContinueTo`, `catchLabel` and
the passes through `exceptionSeq`/`catchBreak`. Semantics tests `labels.go` (Go-checked), proofs in
`Perennial/Proof/.../semantics/`. Cost: 3 definitions, 0 rules, 2 goose cases (`LabeledStmt`,
labeled `BranchStmt`) plus a parameter on `forStmt`/`rangeStmt`, 2 negative tests.

**Not taken.** (B) The label inside the existing `break`/`continue` value, with `doFor`, every range
helper and `map.forRange` taking and comparing a label: changes existing definitions, every loop
goose emits and `wp_for`'s statement (rejected on cost, like Case 10). (C) Goose desugaring with
flag cells and no new definitions: context-dependent translation and more trusted goose code. A
`doForLabeled` primitive that compares the label itself would still need `catchLabel` for
`switch`/`select` and the range helpers.

**Why.** Approved by the owner (upamanyus) directly, 2026-11-22: design A of the stage-0 plan for the
real `fmt`, part 1, "new outcomes `breakTo`/`continueTo` plus `catchLabel` at the labeled
statement", with no new step rules and unlabeled output unchanged.

## Case 43 — ACCEPTED: an untyped float constant is its exact value; a constant of type `float32` is rounded once (branch `goose-float32-const`, issue #667)

**Symptom.** Unsound. An untyped float constant was represented at run time by its `float64`
rounding (`#(W64 bits)`), and `convert_untyped_float32` rounded that again (`float64ToFloat32`);
Go rounds the exact constant once. The same lossy value made `return C` at `T ~int64`, with
`C = 1e18 + 1`, the `float64` 1e18 (and goose `nope`d `var x int64 = C` outside generic code:
`untypedFloatToInt` went through `float64`). Untyped float arithmetic at `float32`
(`float32(1 + 0x1p-24)`) was emitted as `GoOp _ go.untypedFloat` (stuck, conversion dropped).

**Witness.** `const H = 1 + 0x1p-24 + 0x1p-60`: `float32(H)` and `func f[T ~float32]() T { return
H }` give `0x3f800001` in Go (go1.26.0), the model `0x3f800000`; `var z float32 = -1e-50` is `+0`
in Go, `-0` in the model; `func g[T ~int64]() T { return C }` is 1000000000000000001 in Go.
Explicit `T(H)` at `T ~float32` is `0x3f800000` in gc: go/types records `H` at its default type
`float64`, and gc rounds through it.

**Taken.** (1) Goose, `exprSpecial` (+5 lines; `float32` in the PR's first version, extended to
`float64` after the trusted review found its sibling: `const a float64 = 0; x := -a` was a run-time
`GoNeg go.float64`, `-0`, where Go gives `+0`; likewise `-t * 1e-10` underflowing): an expression
go/types records as a constant of a type whose underlying type is `float32` or `float64` is
emitted by `constantLiteral` (`Float32Val`/`Float64Val` of the exact value, `-0` made `+0`). (2) The
representation: `constantLiteral` at an untyped float emits `#(mkRat n d)`, go/constant's exact
numerator and denominator (lowest terms), an existing value form (`intoVal` of a Lean `Rat`, as an
untyped integer is `#(n : Int)`); no new value kind. (3) The rules, one shape per target, all on
`#(mkRat n d)`: `neg_untyped_float` (to `mkRat (-n) d`), `convert_untyped_float64` /
`convert_untyped_float32` (to `ratToFloat64` / `ratToFloat32`, `Float.lean`: `encode (ofConst
q)`, `ofConst` being #654's `roundRat` with a zero result made `+0`),
`convert_untyped_float_to_integer` (`[IsInteger t]`, only at `mkRat n 1`, steps to
`Convert go.untypedInt t #n`; stuck on a non-integral constant, a compile error in Go).
(4) Goose's untyped-float-at-int special case in `identExpr` and `untypedFloatToInt` deleted
(-56 lines): a named untyped float constant is `Convert go.untypedFloat T c`, like every other
untyped constant. (5) Explicit `T(c)` of a constant at a type parameter: goose emits
`Convert go.untypedFloat T` of a float constant's exact value, as for the implicit form (an
integer constant keeps its default type `int`: exact, and `T(0)` at a float type stays runnable),
not what go/types records (`c` at its default type `float64`, then `Convert go.float64 T`).
This follows the spec's Conversions section ("with the value represented as a value of the
type argument"): rounded once. gc rounds through `float64` there (`T(H)` at `float32`:
`0x3f800000`; `T(-1e-50)`: `-0`; `T(1e18 + 1)` at `int64`: 1e18), a divergence recorded neutrally
in `KNOWN_LIMITATIONS.md` ("Floats"); whether gc's behaviour is intended is unresolved.
`convert_float64_to_float32` and `convert_float32_to_float64` (relational like the arithmetic,
#654's `convert`, any NaN of a NaN) are added as ordinary typed conversions. Cost: 3 rules changed, 3 added, 4 definitions; goose +35/-61 lines against `lean`.
Regenerated: `math` (85 untyped constant declarations become rationals, 85 call sites become
`float64` bits) and the goose examples. Tests: semantics
`testUntypedFloatConstAtTypeParam`, `testUntypedFloatConvertAtTypeParam`,
`testUntypedFloatConstToInt`, `testFloat64ConstExprIsConst` (Go-checked and proved), `testFloat32ConstRoundsOnce`
(Go-checked); unittest `float32ConstAt`, `intConstAt`, `compareIntFloat` gold.

**Not taken.** The PR's first version: delete `convert_untyped_float32` (stuck in generic
code). Goose folding every constant at every concrete type (the uniform extension of (1)): the
untyped integer conversions would become dead outside generic code, and it rewrites about 330
sites of generated code and the proofs that step them, for no soundness gain (an integer constant
expression is exact, and a non-representable one is a compile error); kept to the float types,
where run-time evaluation differs (signed zero) and untyped arithmetic needs it. For `T(c)`: following go/types and gc (the PR's second version, double rounding), or a
nondeterministic rule allowing both results.

**Why.** The owner (upamanyus), on #676: goose changes and Lean rules are equally trusted;
prefer a simple uniform semantics, "our Go semantics supports conversions from untyped
constants", which generic code needs, so the conversions must be correct, not deleted: untyped
float constants carry their exact value at run time, and each conversion rounds once. On
explicit `T(c)`: "the semantics follows the Go spec, not gc"; document the divergence neutrally,
not as a gc bug.

## Case 44 — ACCEPTED: every integer-to-float conversion, through one rounding per float type (branch `untyped-int-float64`, PR #682)

**Symptom.** Incomplete. Goose folds binary constant expressions but not unary ones, so `g.Add(-1)`,
`val * -1` or `var x float64 = -1` became `Convert go.untypedInt go.float64` of the constant, with no
rule. Typed conversions to `float64` existed only from `int`, `int64`, `uint`, `uint64`, `int32` and
`uint32`, and none to `float32`.

**Witness.** `var x float64 = -1; var y float64 = -1; x == y` is stuck; so is `float32(n)` of any
integer `n`, and `float64(n)` of an `int8`, `int16`, `uint8`, `uint16` or `uintptr`.

**Taken.** No new rounding definition: every integer-to-float rule steps through Case 43's
`ratToFloat64`/`ratToFloat32` (`encode (ofConst q)`) of the integer, so there is one rounding
definition per float type, for constants and integers alike (for an integer `ofConst` is `ofInt`,
an integer never rounds to `-0`). `int64ToFloat64` and its three siblings are now `ratToFloat64` of
the word's integer (the names kept for their clients; `Theory/Float.lean`'s sign lemmas restated
on `ofConst`, `msb_encode_ofConst_of_nonneg`); the new rules use `ratToFloat64 (sint.Z v)`/`(uint.Z
v)` and `ratToFloat32` directly. `Float64Semantics` gains `convert_untyped_int_to_float64` and the
conversions from `int16`, `int8`, `uint16`, `uint8`, `uintptr`; `Float32Semantics` gains the
conversions from all eleven integer types and `convert_untyped_int_to_float32` (Case 43 covers
`go.untypedFloat` only; the two families do not overlap). Out-of-range constants are compile errors
in Go, so the rules' values for them are never reached. Semantics tests `testUntypedIntToFloat64`,
`testIntToFloat32`, `testIntToFloat64` (`conversions.go`, Go-checked and proved), with values past
2^24 and 2^53 where the rounding is observable (2^k+1 rounds to even, 2^k+3 up to 2^k+4). Cost: 18
rules, 0 new definitions, 0 goose changes.

**Not taken.** Folding unary constants in goose: as trusted as a rule, and a much wider translation
diff. Only the `float64` rule (the first version of the PR): the owner preferred stating that the
semantics supports integer-to-float conversions, of every type.

**Why.** Reviewed by the owner (upamanyus), 2026-11-22 (relayed by coordinator-E): "it's simpler for
us to be able to say 'our go semantics supports integer to float conversions' than it is to say 'our
semantics supports conversions for float64 but not float32'."

## Case 45 — ACCEPTED: the implicit conversion of a type-parameter value to an interface (branch `goose-tparam`)

**Symptom.** Incomplete. `handleImplicitConversion` emitted no `Convert` when the source's and the
target's underlying types were identical, and a type parameter's underlying type is its constraint
interface: for `T any` assigned to `any` both are `interface{}`, so the raw `T` value was stored,
passed or returned at type `any`. Instantiated with a non-interface type, the model compared a
`Loc` (or an `int`) at `go.any` and was stuck. Found in zap's `pool.Pool[T].Put(x T)
{ p.pool.Put(x) }` (etcd-grove claim #40).

The same condition dropped an explicit conversion between two type parameters with identical
constraints, which was unsound: `func f[T, U ~int | ~float64](x U) T { return T(x) }` at
`f[int](3.5)` returned the float's bits as an `int`, where Go truncates to 3.

**Witness.** `func f[T any](x T) any { return x }; f(3) == any(3)` is stuck.

**Taken.** In goose only: an identical source and target emit nothing; otherwise a source that is a
type parameter always gets `Convert T <target>`, as every other source with a different underlying
type does; the semantics already has the rule (`convert_to_interface`: the identity when `T` is
instantiated with an interface type, `interface.mkOk T v` otherwise). One condition in
`handleImplicitConversion`, which every implicit-conversion site (arguments, results,
assignments, composite-literal elements, explicit conversions) goes through. Semantics tests
`testGenericToInterface` (Go-checked and proved; stuck before the change) and
`testGenericToInterfaceLiteralClosure` and `testGenericConvertTypeParams` (Go-checked; the latter
is now `Convert U T`, whose float-to-int case the semantics leaves arbitrary). Cost: 0 rules, 1 changed goose condition.
Perennial's own translations (std, models, examples but the test packages) regenerate unchanged.

**Not taken.** A goose branch on the target being an interface: the type parameter's own
instantiation decides what the conversion does, which is the semantics' job.

**Why.** Proposed in etcd-grove's `notes/perennial-changes.md` (zap pool entry); the change asked
for by the owner's coordinator, 2026-11-23.

## Case 46 — ACCEPTED: `recover()` in a function or method called by `defer`: `F'deferred` takes the cell (branch `goose-deferred-recover`)

**Symptom.** Incomplete. Goose translated `recover()` only directly in a function literal that is
the operand of `defer` (it reads the deferring function's `$panic` cell lexically) and refused it in
a named function or method, whose body cannot see that cell. Go recovers when the deferred function
is a named function, a method or a method value (spec, "Handling panics"); `fmt`'s
`handleMethods` defers `p.catchPanic(p.arg, verb, "Error")` (#671 stage 0, item 2).

**Witness.** `func (c *catcher) catch(res *uint64) { if r := recover(); r != nil { *res =
r.(uint64) } }; func methodRecover() (x uint64) { c := &catcher{}; defer c.catch(&x);
panic(uint64(7)) }` (Go: 7); `semantics/recover_deferred.go`.

**Taken.** No GooseLang definition or rule. Goose: each translated function or method `F` whose own
body calls `recover()` (`recoveringFuncs`, outside nested literals) is emitted only as `F'deferred`
(its own `GoString`/`FuncUnfold`, or a `MethodUnfold` in place of `F`'s for every method-set entry of
`F`, including the pointer-receiver wrapper and promotions; the method sets themselves are unchanged),
which takes the cell as an extra parameter `$recover` after the receiver, and its `recover()` is
`recoverPanic $recover`. The ordinary `F` keeps its `GoString` and method-set entries but has no
declaration and no `FuncUnfold`/`MethodUnfold`: a direct call or a dynamic `defer` of it is
translated but unprovable (Go recovers under a dynamic `defer f()`, so `nil` would be unsound; a
refusal would also reject packages that only mention `F` as a value or a method-set entry). `defer F(args)`
/ `defer x.M(args)`, with `F` a function of the package or `M` a method of a concrete type in that
set, defers `$f $panic args` with `$f` the `'deferred` function or method value, and marks the
function `with_defer_recover:`. A deferred literal that itself defers a recovering literal or
`F'deferred` binds its own `$panic` (its `with_defer_recover:`), which shadowed the deferring
function's cell, so its `recover()` read `nil` (unsound, found by the trusted review; the
literal-only form predates this change): such a literal, if it also calls `recover()` itself (so
the deferring function binds `$panic`), is now `let: "$recover" := "$panic"` around its body, and its
`recover()` reads `$recover`, as an `F'deferred` does (`defersRecovering`; semantics tests
`outerSeenByLiteral`, and `defersOnlyRecovering` for a literal that only defers one). A function value, method value or interface method is deferred as
today and reaches the undeclared `F` (`KNOWN_LIMITATIONS.md`). Functions without `recover()` translate
byte-for-byte as before: every other gold file and the regenerated std-lib and model output
(go1.26.0) are unchanged. No translated function of the std-lib, the models or etcd-grove (all 71
projects of its `etc/goose.py`, translated with this branch) calls `recover()` outside a deferred
literal, so only the goose semantics and unittest examples have an `F'deferred`, and no proof uses
an ordinary `F`. The negative test `recover_indirect` (a deferred named helper) is deleted,
since that program now translates. Proof side: no new lemma; `F'deferred`'s spec takes the cell's
points-to, its proof reads it with `wp_recoverPanic`, and the caller passes `pnc` from
`wp_with_defer_recover`. Semantics tests (Go-checked and proved): a deferred method and a deferred
function that recover the value, a re-panic, an `F'deferred` with its own recovering literal (two
cells), and a deferred function when nothing panics; unittest gold `recover_deferred.go` with the
`handleMethods`/`catchPanic` shape, value receivers, an interface conversion, and the unprovable
shapes (method value, interface method, function value, direct call). Cost: 0 definitions, 0 rules, 1 `deferStmt` branch, 1 new kind of generated
declaration, about 100 goose lines.

**Not taken.** (B) The goroutine's panic state and the running deferred frame in the semantics:
faithful also for dynamic `defer f()`, but a large semantics change. (C) Inlining `F` into a deferred
literal: not compositional, fails on recursion. `recover()` in the ordinary `F` as `nil`: Go's value
for a direct call, but unsound under a dynamic `defer`.

**Why.** Approved by the owner (upamanyus), 2026-11-22 (#671 stage-0 plan, part 2, design A), with a
refinement: functions with no `recover()` get no second version and translate exactly as today.
The owner then chose to emit only `F'deferred` (option (b), 2026-11-23), instead of also a stuck
ordinary `F`, on the condition that no proof in Perennial or etcd-grove uses the ordinary `F` of a
recovering function; none does.
## Case 47 — ACCEPTED: an index read of a slice passes `IndexRef` its operands in order (branch `fix-index-slice-operands`, issue #643)

**Symptom.** Incomplete (stuck where Go runs). `index_slice` stepped `⟦Index (go.SliceType e), (#s, #i)⟧`
to `GoLoad e (IndexRef (go.SliceType e) (#i, #s))`, and no rule takes `IndexRef` of a slice type with
the index first (`index_ref_slice` takes `(#s, #i)`), so the read stopped there. Goose emits `Index`
on a slice only when the operand's type is a type parameter (a read of a slice-typed operand is
`IndexRef` and a load), so only generic code instantiated at a slice type met it. Reported from a
proof of `unicode/utf8.Valid`.

**Witness.**

```go
func first[S ~[]byte | ~string](s S) byte { return s[0] }
// first([]byte{1}): Go returns 1; the model was stuck.
```

**Taken.** The operands in `index_slice`'s right-hand side swapped to `(#s, #i)`. Cost: 1 changed
semantics line, 0 new rules, 0 goose changes. Semantics tests `testIndexGenericBytes`,
`testIndexGenericNamedBytes` (a named byte-slice type) and `testIndexGenericString` (the string
instantiation, which never used the rule), all proved; the two slice proofs do not go through with
the operands reversed.

**Siblings.** None: `index_array`, `string_index`, `index_ref_array` and every use of `IndexRef` in
`Golang/Defn` take the container first.

**Why.** The user, on the issue's proposed one-line diff: "I think [it] is valid issue. Fix it in a
branch, so I can make a PR. Also add a regression test for it."

## Case 48 — ACCEPTED: Go model overlays, the mechanism (branch `goose-model-overlay-s0`, issue #692, stage S0)

**Symptom.** Trust in the wrong place. A package's trusted parts were hand-written GooseLang
(`TrustedCode/*.lean`, much of it pasted goose output of Go quoted in a docstring), a separate Go
model package called from Lean glue (`goose/model/pool`), or a whole file added by `-overlay`.
Nothing replaced one declaration of a real package by Go, and nothing tied a model to the real
package's API.

**Witness.** `internal/sync.Mutex.Lock` is a hand-written `.impl` over `lock.lock`, and its type's
layout `Mutex.underlying := go.bool` is trusted too, although Go's own `state int32` and a CAS loop
express it.

**Taken.** One mechanism (D1): a `[model]` table in the package's config, with `dir` and an explicit
`replaces` list checked both ways (D2). One builder in `goose/util` that every command loads
through: it splices each model declaration in the place of the real one between `//line`
directives (keeping initialization order), adds the model's other declarations in
`zz_gomodel_<file>.go`, and refuses a model that changes the real package's API (D5). Whole-package
models (`["*"]`) and additions only (`[]`) are the same table. The standard-library models' choice
and stuck points are calls of `internal/gomodel` (D3), a package only the overlay adds; its three
functions are primitive stubs. Cost: a builder of about 1500 lines (`goose/util/model.go`) and its tests, 0 semantics rules,
0 changed translations; the trusted text of a model becomes its Go, reviewed side by side with the
real source (`review-trusted` R12).

**Not taken.** Keeping Lean models plus #692's `[layouts]` table for layouts (more hand-written Lean,
a second mechanism); detecting replacements by shared names (a model could shadow a real
declaration silently).

**Why.** The plan "Go model overlays" (#692), decisions D1–D7 approved by the owner as recommended,
2026-11-23. The toolchain check found that go1.26.0's `go list` does not find a standard-library
package added by an overlay through `go/packages`; go1.26.11 and go1.27 do.

## Case 49 — ACCEPTED: the zero values and `==` of `complex64` and `complex128` (branch `semantics-complex-zero`)

**Symptom.** Incomplete. `go.complex64` and `go.complex128` had no `↓u` fact and no
`TypeRepr`, so `GoZeroVal` and with it `TypeAssert2` at them were stuck: a type switch with a
`case complex64:` (fmt's `printArg`, whose complex cases precede the integer, string and `[]byte`
ones) was stuck on every argument.

**Witness.** `var x any = float32(0); switch x.(type) { case complex64: ...; case float32: return
true }` returns true in Go; the model is stuck at `TypeAssert2 go.complex64`.

**Taken.** The float scheme for the two complex types: `Complex64Semantics` and
`Complex128Semantics`, siblings of `Float32Semantics`/`Float64Semantics` with their
`go_zero_val_*` (`TypeReprUnderlying go.complex64 (w32 × w32)`, the real and imaginary parts as
`float32` bit patterns; `w64 × w64` for `complex128`), `comparable_*`, `underlying_*` and `eq_*`
(`==` is the float `==` of both parts, the spec's "equal if both `real(u) == real(v)` and `imag(u) ==
imag(v)`"), and a `ZeroVal (V × W)` instance (the pair of zero values: `0+0i`, both parts `+0`).
Cost: 8 rules (2 classes of 4 fields), 1 instance, 0 goose changes. Semantics tests
`testTypeSwitchComplex`, `testAssertComplexFails`, `testComplexZeroValue` (`complex_types.go`,
Go-checked and proved). Arithmetic, conversions, `real`/`imag`/`complex`, complex constants and
loads and stores (a complex variable, field or element in memory) stay stuck or refused by goose.

**Not taken.** A carve-out for `TypeAssert2` at the complex types (a rule that a complex assertion
on a non-complex interface fails); a byte-cell (`IsPlainScalar`) representation, which has no
16-byte word for `complex128`.

**Why.** Approved by the owner (upamanyus) as a self-contained semantics improvement, 2026-11-24
(relayed by coordinator-E): complete the uniform scheme the way `float32`/`float64` are done.
## Case 50 — ACCEPTED: unary `+` is the identity (branch `unary-plus`)

**Symptom.** Incomplete. goose translates `+x` as `GoUnOp GoPos t`, but no semantics rule stepped `GoPos`
at any type, so `cmp.Compare` (`return +1` for `x > y`) was stuck; found by etcd-grove's proof of mvcc's
`hashStorage.Store` over `slices.SortFunc(..., cmp.Compare)` (etcd-grove #18).

**Witness.** `func f() int { return +1 }` is stuck; so is `+x` for a variable `x` of any integer or float type.

**Taken.** An identity rule `pos_<t>` beside each `neg_<t>` in `Golang/Defn/Predeclared.lean`, at the same
types (`untypedInt`, the eleven integer types, `untypedFloat`, `float64`, `float32`; the named types through
`go_un_op_underlying`): `⟦GoUnOp GoPos t, #v⟧ ⤳[under] #v` (`⤳` at the untyped types). 15 rules, no goose
change. Semantics tests `testUnaryPlusInt`, `testUnaryPlusUntypedAndNamed`, `testUnaryPlusFloat`
(`unary_plus.go`); Go evidence `unary_plus_test.go`: `+x` is `x` bit for bit at the float types (-0, the
infinities, NaN payloads) and at the integer extremes.

**Not taken.** Folding `+x` to `x` in goose (a goose branch for what is one rule per type in the semantics).

**Why.** "A self-contained completion of the `neg_*` scheme": the same types, the identity, floats bit for
bit including -0 and NaN (Upamanyu, via coordinator-E, etcd-grove #18).

## Case 51 — ACCEPTED: a string is no longer than the address space (branch `string-len-maxaddr`)

**Symptom.** Incomplete (precision): `len(s)` of a string was an `AngelicExit` only from `2^63`
bytes, so proofs got `len(s) < 2^63` and no more. `strconv.appendQuotedWith`'s capacity
`len(buf)+1+len(s)+1` then wraps for `len(s) ∈ {2^63-2, 2^63-1}`, and `fmt`'s `%q` needed
`s.length ≤ maxAddr` from every caller, which callers formatting arbitrary strings cannot give.

**Witness.** `strings.Repeat("a", 1<<47+1)` ends with `runtime: out of memory` (fatal);
`strings.Repeat("a", 1<<48+1)` panics `makeslice: len out of range`. No gc program on
linux/amd64 holds a string longer than `maxAddr = 2^47`.

**Taken.** `internal_string_len_step`'s exit moves from `2^63` to `maxAddr` (one condition in
one rule, `Golang/Defn/String.lean`), the bound heap byte slices get from allocation; a
`KNOWN_LIMITATIONS` entry (Allocation) records the divergence from the Go spec, which bounds a
string's length only by `int`. `wp_string_len_maxAddr` exposes the bound.

**Not taken.** Keeping a `len(s) + 2 < 2^63` premise on `%q` (pushes an undischargeable
obligation to every caller); bounding strings by modelling them in the heap (large change).
The sibling `array_length_step` keeps `2^63`: array lengths are bounded by Go's types.

**Why.** Upamanyu, 2026-11-24: "I'm ok with constraining executions to only those that have
strings on the heap that are less than `maxAddr` size."

## Case 52 — ACCEPTED: `panic(nil)` is stuck (branch `panic-nil-stuck`, issue #674)

**Symptom.** Unsound. `panic.impl` raised its argument as is, `nil` included, and
`wrapDeferRecover` takes a `nil` `$panic` after the deferred chain to mean "recovered", so
`panic(nil)` in a function with a recovering deferred literal returned normally whether or
not `recover()` ran, and `recover()` returned `nil`.

**Witness.** `func f() (ok bool) { defer func() { ok = recover() != nil }(); panic(nil) }`:
Go (1.21 and later, default `GODEBUG`) returns `true`, `recover()` giving a
`*runtime.PanicNilError`; the model returned `false`. Semantics `panic_nil.go`.

**Taken.** `panic.impl` is `if: v =⟨interface{}⟩ nil then Panic "panic called with nil
argument" else Raise v`: stuck, like the model's other run-time panics (one test in one
trusted definition, no new rule). `wp_panic` takes `p : GoInterfaceOk` (a non-`nil`
argument); its callers already panicked with `interface.ok _`.

**Not taken.** Modelling `*runtime.PanicNilError` (a runtime type, its methods and a value to
raise, for programs that recover `panic(nil)`, which none needs); changing `$panic`'s
"not panicking" encoding.

**Why.** The simpler sound option of the issue, chosen by the coordinator (etcd-grove,
issue #674): it removes a behaviour Go does not have and adds none.

## Case 53 — ACCEPTED (plan, by coordinator-E; for Upamanyu's look with the reflection packet): the channel and pointer `Convert` rules take Go's premises (branch `convert-narrow`, etcd-grove#59)

**Symptom.** Unsound (more defined than Go). `convert_channel` was an `[under]` rule stepping
`Convert (chan d1 E) (chan d2 E)` for any directions, and `convert_pointer_same_underlying` an
`[under]` rule on `Convert (*A) (*B)` for `A`, `B` of the same underlying type; through
`convert_underlying` the latter also stepped between named pointer types `type P *A`, `type Q *B`
(and `P` to `*B`), whose underlying types `*A` and `*B` are not identical.

**Witness.** From the reflection differential harness (`goose/model/reflect/harness`), all
compile errors in Go (and `reflect`'s `Convert` panics), all stepping in the model:
`(chan<- int)(r)` for `r : <-chan int`; `(<-chan int)(s)` and `(chan int)(s)` for
`s : chan<- int`; `myRecvChan(c)` for `c : myChan` (`type myChan chan int`,
`type myRecvChan <-chan int`: both named); `(*S1b)(p)` and `(*struct{A int})(p)` for
`p : PS1x` (`type PS1x *S1`, `type S1b S1`).

**Taken.** The rules are stated on the types themselves (plain `⤳`, not `⤳[under]`), with Go's
premises, so `convert_underlying` no longer reaches them and the `[under]` route converts
channels and pointers only between identical underlying types (`is_convert_underlying_same`):
`convert_channel_to_unnamed` (`[t ↓u chan E]`, to `chan d E`) and
`convert_channel_from_unnamed` (`chan E` to `[u ↓u chan d E]`), the two halves of Go's
assignability rule "V a bidirectional channel, identical element types, V or T not named"
(instance search cannot take a disjunction premise); `convert_pointer_same_underlying` keeps its
statement, as a plain step on the unnamed pointer types. Cost: one rule split in two, one rule's
tag dropped; no goose change. Witnesses: harness `TestConvertLeanRules` (the rules step on no
case Go rejects, and on no corpus pair Go rejects; under the old rules it reports the six cases
and the corpus pairs they reach);
`Perennial/Tests/ConvertRules.lean` (the legal conversions still step by instance search). The
related unexported-field-name gap went to `KNOWN_LIMITATIONS` (no proof reaches it).

**Not taken.** Keeping the rules and relying on goose emitting only type-checked conversions
(true for static code, but the rules are the semantics: `ConvertAt` takes run-time types);
a `[NotNamed t ∨ NotNamed u]` premise (not instance-findable).

**Why.** coordinator-E on etcd-grove#40 (7171395499): "Narrowing two semantics rules that are
more defined than Go only shrinks trust, so it's inside what I decide. … Restate
`convert_channel` on the literal types with Go's premise: `d1 = sendrecv`, with one side
unnamed. Make the pointer rule apply only to unnamed pointer types; keep the `[under]` route
only for identical underlying types." The diff goes to Upamanyu with the reflection packet's
item 1.

## Case 54 — ACCEPTED: `crypto/rand`'s reader, translated down to a Go model of `sysrand.Read` (branch `crypto-rand-reader/2026-12-01`)

**Symptom.** Incomplete. `crypto/rand.Reader` was a trusted initializer storing an interface value
of a type with no methods in the model (`crypto/internal/rand.reader`, untranslated), so
`rand.Reader.Read(p)`, `io.ReadFull(rand.Reader, p)` and `rand.Read(p)` were stuck; google/uuid's
`NewRandomFromReader` could not be translated from its real code.

**Witness.** `goose/testdata/examples/cryptorand`: `io.ReadFull(rand.Reader, b)` and `rand.Read(b)`
of a 16-byte `b`; Go (go1.26.11, `-tags purego`) returns `16, nil`.

**Taken.** Translate the real code (`crypto/rand.{Read, Reader}`, `crypto/internal/rand`, `drbg.Read`
and its `init`, `fips140`'s `init`, `strings.ContainsAny`), with: a Go model overlay of
`crypto/internal/sysrand.Read` (arbitrary bytes into `b`, then return or `syscall.Exit(2)`), the one
model of the entropy source; a Go model overlay of `fips140.CAST` (Go's body up to its `Enabled`
check, then stuck, through a stub `stuck` trusted as `internal/gomodel.Stuck`'s model, since the go
command lets `crypto/internal/fips140` import only `crypto/internal/...`); a trusted
`fips140deps/godebug.Value.impl` for `"#fips140"` (`godebugFips140` or `""`); `check` not translated
(FIPS 140-3 mode: the model is stuck in `drbg`'s `init` where Go panics in `check`'s); two skip
entries (`cryptocustomrand`, `failfipscast`). `crypto/rand.Reader.init` and `internalReader.ty`
removed. Cost: no goose branch, no semantics rule; two overlays (about 15 lines of Go), two
trusted `.impl`s (about 10 lines of Lean). The initialization's specs take the condition on the
initial state `godebugFips140 = "" ∨ godebugFips140 = "off"`.

**Not taken.** P0, a `println` rule in goose and the semantics (a rule at every arity had made
the semantics inconsistent for `min`/`max`, #718); a generic `AngelicExit` model of the runtime's
`fatal`; an overlay of `sysrand.read` (which keeps Go's `fatal` reachable) or of `unix.GetRandom`
with an availability premise; an overlay of `drbg.Read` (B: keeps the FIPS-mode gap of the
untranslated initializers); a named premise `GodebugFips140Off` in the new specs.

**Why.** Upamanyu (2026-12-01): plan A, translating the real code; such conditions are
"conditions on the machines' initial state, written plainly over `crypto.fips140.godebugFips140`
... with no intermediate definition"; the one trusted model of the entropy source is a Go
overlay of `sysrand.Read` itself; `fatal` gets no model anywhere, because a future `fatal` call
might signal a bug (a call stays stuck, and `crypto/rand.Read`'s is proved unreachable for the
default reader); no `println` rule: find the smallest form for the FIPS-mode printers that needs
none.

## Case 55 — ACCEPTED: the Go models' exit primitive, `internal/gomodel.Exit` (branch `gomodel-exit/2026-12-02`)

**Symptom.** Not a semantics bug: the Go model of `crypto/internal/sysrand.Read` ended its exit
branch with `for { }` (branch `sysrand-noexit`), because `syscall.Exit(2)` imported Perennial's
`syscall`, whose translation collides in Lean with a program's own (etcd-grove's declares
`Perennial.syscall.Exit.impl` too). The executions were `AngelicExit`'s, but the Go text read as a
liveness bug.

**Witness.** `Perennial/Proof/crypto/internal/sysrand/Read.lean` (the exit branch's WP, through
`internal.gomodel.wp_Exit`); real use etcd-grove's raft through `crypto/rand`
(`lockedRand.Intn`).

**Taken.** An exit primitive in `internal/gomodel`: `syscallExit(code int)`, a body-less
`go:linkname` to `syscall.Exit` (the symbol the runtime's `syscall_Exit` pushes; gomodel cannot
import `syscall`, which imports it), trusted, with model `AngelicExit`; `Exit(code int)`, translated
Go over it, which the models call. `syscall.Exit.impl` is defined as
`internal.gomodel.syscallExit.impl` (the same Go function), so `AngelicExit` is written once. The
overlay calls `gomodel.Exit(2)`. Cost: no goose branch, no semantics rule; one trusted `.impl`
(two lines), which replaces `syscall.Exit`'s; gomodel now imports `unsafe` (for the linkname), so
its `initialize'` initializes `unsafe`.

**Not taken.** `for { }` (the executions are right but the Go says "spin"); a trusted `Exit` with a
Go body (goose translates `Exit`'s body, so R2 puts the trust on the body-less `syscallExit`); a
`select {}` Go body (blocks in gc where Go exits).

**Why.** Upamanyu (2026-12-02): a spin loop in Go code reads as a liveness problem; the model should
say "exit" explicitly.

## Case 56 — ACCEPTED: the process environment, `state.env` and `GetEnv` (branch `env-primitive/2026-12-02`)

**Symptom.** Incomplete. The model had no process environment: `syscall.Getenv` and `os.Getenv`
were names-only (a call is stuck), so a program's reading of its environment could only be
axiomatized downstream (etcd-grove's `os.Getenv.wp_proof` over an opaque value for the whole run,
which a model returning the machine's real value would contradict).

**Witness.** `os.Getenv("GRPC_BINARY_LOG_FILTER")` in gRPC's `internal/binarylog.init` is stuck;
in Go it returns the launch environment's value (`goose/model/runtime/env_test.go`).

**Taken.** A field `env : GoString → GoString` of the core `state` (each machine's), with a docstring
saying which function a real process has (the value of the first entry `k=…` that contains `=` with `k` before its first `=`, `""` otherwise,
`""` for the empty key and keys containing `=`); one `PrimOp1`, `GetEnvOp`, and one rule,
`GetEnvS : BaseStep (GetEnv #k) σg [] #(σg.1.env k) σg []`; one field of `Crash`,
`env : σ'.env = σ.env` (a restart relaunches the program with the same environment: an assumption
about the deployment, so said in its docstring). Ghost side:
`GooseLocalGS.goose_env`, the state interpretation's pure conjunct extended to
`σ.env = L.goose_env`, `goEnv`, `wp_GetEnv`, and every adequacy theorem hands its node proofs
`hG.goose_localGS.goose_env = σ.env` next to the Go context. Go: `syscall.Getenv` a `MODEL:`
(`envGet(key)`, `found` chosen when the value is `""`) over the primitive stub `envGet` (trusted,
`λ: "key", GetEnv "key"`); `os.Getenv` translated from its real body, over
`internal/testlog.Getenv` (translated: `logger` is nil for good, in testlog's `isPkgInit`) and the
model. Cost: no goose branch; one semantics rule and one crash field; one trusted `.impl` (one
line) and one Go model (three lines). Evidence: a re-exec test with crafted `envp`s (unset,
`K=`, duplicates, values and keys with `=`, entries without `=`, the empty key; random
environments) against `/proc/self/environ`, with the real Go and under the model overlay.

**Not taken.** The environment as an extension's state (every program's extension list would need
it, and a statement would read `(ExtIn ..).get σ.world`); `runtime_envs` as the primitive over a
raw `envp : List GoString` (the statements would need a lookup definition); a `SetEnv` (nothing
needs it, and the models that read `GODEBUG` once rely on it not changing); an arbitrary
environment after a restart (a condition on the initial state would say nothing of the second
boot); a Go model of `os.Getenv` (the real body translates, review-trusted R2).

**Why.** Upamanyu (etcd-grove#81, 2026-12-02) approved the design: a core field, so a statement says
`σ.env k` plainly; the restart rule `Crash.env` accepted because deployments relaunch with the same
environment (etcd-grove's `examples/lib/robust/run.go`, `m.Start(r.cmd.Path, args, r.cmd.Env, …)`
for every start), to be documented in the rule's docstring.

**Superseded (2026-12-04, etcd-grove#80).** Upamanyu: the environment is OS-specific and does not
belong in core GooseLang. `state.env`, `GetEnv`/`GetEnvS`, `Crash.env`, `goose_env`/`goEnv` and the
adequacy theorems' environment hypothesis are removed; `envGet.impl` is `ExternalOp "os" "Getenv"`,
the operation of an OS extension named `os` whose per-machine state holds the environment and whose
crash relation keeps it (etcd-grove's `fsExt`); without one, the call is stuck. The specs and proofs
of `syscall.envGet`, `syscall.Getenv` and `os.Getenv` move to the extension's repository (Perennial
cannot prove a spec of an extension operation it does not have).

## Case 57 — ACCEPTED: unary `^` of an untyped integer constant (branch `untyped-complement/2026-12-03`)

**Symptom.** Incomplete. goose translates `^c` of an untyped integer constant `c` as
`GoUnOp GoComplement go.untypedInt` (it folds untyped binary expressions, not unary ones), but no rule
stepped it, so grpc's `internal/mem` `SimpleBufferPool.Get` (`(size + goPageSize - 1) & ^(goPageSize - 1)`,
at `int`) was stuck; found by etcd-grove's proof of grpc's buffer pools (etcd-grove #81).

**Witness.** `func f() int { return ^0 }` is stuck; so is `(n + 4095) & ^4095` for an `int` `n`.

**Taken.** `complement_untyped_int (v : Int) : ⟦GoUnOp GoComplement go.untypedInt, #v⟧ ⤳ #(-v - 1)` beside
`neg_untyped_int`/`pos_untyped_int` (the Go spec: the mask of `^` is -1 for signed and untyped
constants, so `^x = -1 ^ x = -x - 1`, exact at any size). One rule, no goose change; the typed
`complement_*` rules are unchanged (at an unsigned type Go rejects the negative constant, so the
conversion rules never see one there). Semantics tests `testUntypedComplement`,
`testUntypedComplementLarge` (beyond 64 bits, through float64), `testUntypedComplementMask`,
`testTypedComplement` (`untyped_complement.go`), all proved; Go evidence `untyped_complement_test.go`:
go/types' constant evaluation of `^(x)` against `-x - 1` for small, 64-bit-boundary and 100- to
500-bit constants, the compiler's folding, the page mask at `int`/`uint64`, and typed `^` at
`uint8`/`int8`/`int64`/`uint64` unchanged.

**Not taken.** Folding `^c` in goose (a goose branch for what is one rule in the semantics, as Case 49),
or a `MODEL:` rewrite of grpc's code to `& -goPageSize`.

**Why.** "A complement rule for untyped integer constants, mirroring `neg_untyped_int`" (approved via
coordinator-E, etcd-grove #81).

## Case 58 — ACCEPTED: float-to-integer conversions are precise in range (branch `ceil-value-spec/2026-12-08`)

**Symptom.** Incomplete (less defined than Go, which is sound but too weak). `T(x)` of a `float64`
or `float32` to an integer type was `ArbitraryInt` on every input (Case 13), from before floats had
an IEEE 754 model. So `int64(math.Ceil(d.Seconds()))` (etcd's `NewServer`, `minTTL`) had no bound,
nor `math.isOddInt`'s and `math.pow`'s `int64(yi)`.

**Witness.** `x := 2.5; return int64(x) == 2` is true in Go and not provable in the model; likewise
`uint(-0.5) == 0` (`Perennial/ProgramLogic/FloatToIntTest.lean`).

**Taken.** `convert_float64_to_integer` and `convert_float32_to_integer` edited in place (one rule
per instruction, as before): when `float64Trunc x = some n` (the truncation toward zero of a finite
`x`) and `n` is within `go.integerBounds T`, `T(x)` steps to `T(n)` of the untyped integer `n`
(`Convert go.untypedInt T`, the scheme of `convert_untyped_float_to_integer`); otherwise (NaN, `±∞`,
out of range) to `Convert go.uint64 T ArbitraryInt` as before. New trusted definitions:
`float64Trunc`/`float32Trunc` (`Defn/Float.lean`, 8 lines) and `go.integerBounds` (`Predeclared.lean`,
an `if` over the 11 integer types). No goose change, no new rule. Evidence: the `f64toT`/`f32toT`
vectors of `docs/design/float/gen` checked by `check.lean` (boundaries `2^k` and their neighbours,
`±2^63`, `2^64`, negative fractions to unsigned types, NaN and `±∞` counted as arbitrary), and
`TestFloatToIntTruncates`. Proofs that stepped `int64(x)` with `wp_ArbitraryInt` (`math.isOddInt`,
`math.pow`) use `wp_float64_to_int64`.

**Not taken.** A conservative `x > -1` premise for unsigned targets (a negative fraction to `uint`):
Upamanyu dropped it, "the test is whether the truncation fits". A second rule beside the arbitrary
one (the `Float64ToInt64Semantics` lesson: one rule per instruction).

**Why.** Upamanyu (etcd-grove#90, 2026-12-09, via coordinator-E): "the precise thing for integers that
fit, and nondeterministic outputs otherwise".

## Case 59 — ACCEPTED: a type parameter's Lean names come from one function (branch `goose-tparam-prime/2026-12-09`, issue #722)

**Symptom.** Translation wrong (refused by Lean, so incomplete, never unsound). A type parameter `p` has
two Lean binders, its `go.GoType` (`LeanIdent(p)`, which renames `p` to `p'` when `p` is in
`primedNames` or `LeanShadowNames`) and the Lean type of its values (`p + "'"`). For `Index`, `Val`,
`Int`, `W64`, ... both were `p'`, and the second shadowed the first: `Box.TypeAssumptions` of
`type Box[Index any] struct{ X Index }` had `∀ (Index' : go.GoType) (Index' : Type) [TypeRepr Index'
Index']`, a type error. proofgen printed both names raw (`({{$p}} : go.GoType) {{{$p}}' : Type}`), so a
parameter named like a Lean keyword (`at`) or needing «» quoting (`Ä`) gave a `GeneratedProof` that does
not parse.

**Witness.** `type Box[Index any] struct{ X Index }` (Code); `type K[at any] struct{ A at }`
(GeneratedProof).

**Taken.** `glang.TypeParamValue(p) = ToIdent(p) + "'"`, the value type's name, beside `ToIdent`; every
place goose (`primed`, the `type_repr` binders of named and unnamed generic structs, `toLeanTypeP`) and
proofgen (its four template binders, through `tpGo`/`tpVal`, and `toLeanType`) prints a type
parameter's names uses `LeanIdent(p)` and `LeanIdent(TypeParamValue(p))`. `Index` now has `Index'` and
`Index''`; a name `ToIdent` keeps (`T`) has `T` and `T'` as before, so every existing translation
regenerates byte for byte. Cost: 0 goose branches, 0 semantics rules, about 12 changed lines. Tests: a
glang unit test that the binders of one parameter, and of two different ones, are distinct over every
name in `primedNames`, `LeanShadowNames` and `LeanKeywords`; `unittest/generics/renamed_params.go`
(renamed, keyword and «» names in generic structs, nested and indirect field types, a non-struct generic
type, an unnamed generic struct, a generic interface, receivers renaming the parameters, a generic
function); semantics tests `testGenericRenamedParams` and `testGenericRenamedParamsDistinct`
(instantiations differing in argument order are different types), proved.

**Not taken.** Fixing proofgen separately: it was found by the new tests and was not in the first
plan, but it is the same scheme (a type parameter's names not printed through the one naming function),
so it is fixed with it. Two other bugs found while testing are separate items: blank type parameters
(`type B[_ any, _ any]`: both binders `«_»`) and a type parameter named like its own type
(`type Box[Box any]`).

**Why.** The user approved the plan ("Your fix seems plausible to me, please make sure you have
comprehensive test cases for it") and chose to fix proofgen on the same branch.

## Case 60 — ACCEPTED: a blank type parameter is named by its position (branch `goose-blank-tparams/2026-12-09`, issue #723)

**Symptom.** Translation wrong, and in one place silently. Every blank type parameter (`_`) was printed
as the binder `«_»`, so a list with two of them had two binders of one name, and each use referred to
the last. A generic type, function or interface with two blanks was refused by Lean (`type B[_ any, _
any]`: "This instance has 1 argument that cannot be inferred"). A method whose receiver names two
parameters blank was not: `func (p Pair[_, _]) asAny() any { return p }` compiled to `Pair.asAny.impl
(«_» «_» : go.GoType)` with body `Pair.ty «_» «_»`, the second argument twice, so `asAny` of a
`Pair[uint64, bool]` boxed a `Pair[bool, bool]`, and a type assertion the model accepts panics in Go.

**Witness.** `type B[_ any, _ any] struct{ X uint64 }` (Code refused); `func (p blankPair[_, _])
asAny() any { return p }` (accepted, wrong descriptor): `testGenericBlankReceiver`.

**Taken.** `glang.TypeParamName(p, i)`: the i-th parameter of a list, declared `p`, is named `p`, or
`_#tp<i>` when blank (no Go identifier contains `#`, and no blank struct field is named so). goose
names every type parameter through it: from `go/types` by `typeParamName(tp)` (`tp.Index()`, the
position in its own list, the receiver's for a method) and from the AST by `typeParamList`; proofgen
the same. Names other than `_` are unchanged, so every existing translation regenerates byte for byte.
Cost: 0 goose branches, 0 semantics rules, about 30 changed lines. Tests: glang unit tests (blank
names distinct at every position and from every other name, `_0` included; never a Go identifier;
no binder of a type parameter is a blank field's name `_#i` or projection `_#i'`);
`unittest/generics/blank_params.go` (one, two and interleaved blanks; receivers blanking some, all
or none of a type's parameters; a non-struct type, an interface, a field of unnamed struct type, an
alias, two generic functions; blank parameters beside blank fields, in named and unnamed structs); semantics tests `testGenericBlankParams`, `testGenericBlankParamsDistinct`
(instantiations differing only in a blank are different types) and `testGenericBlankReceiver` (a blank
receiver's and a blank function parameter's values keep their arguments' order), proved.

**Not taken.** Naming blanks `_0`, `_1`: a Go parameter may be named `_0`, so `[_0 any, _ any]` would
collide. Naming them `_#i`, as blank struct fields are (the first version): the trusted review found
that the value type `«_#0'»` is then the projection of a blank field 0, which proofgen binds beside it
(`type S[_ any] struct{ _ uint64; X uint64 }`: GeneratedProof refused). Two bugs found while testing are separate items (both refused by Lean, both on `lean`): a
struct field named like a type parameter (`type Box[A any] struct{ A A }`: the projection `A'` is the
value type's name), and a field read directly off a value of a generic type that is not a variable (`b.WithFirst().X`,
`S[bool]{X: 2}.X`: `StructFieldGet Two.ty`, without type arguments).

**Why.** The user asked to fix #723 next, on a branch off #722's, and approved the plan (position names
`_#i` through one function; tests including the type-assertion check against a wrong fix).

## Case 61 — ACCEPTED: every type parameter's Lean binders are decorated (branch `goose-tparam-decorate/2026-12-09`, issues #724, #726)

**Symptom.** Translation wrong (refused by Lean every time found, so incomplete, not unsound). A type
parameter's Lean binders (`p : go.GoType`, `p' : Type`) are the only Lean binders a Go name becomes, and
they captured names the translation uses unqualified where they are bound: the declaration's own name
(`type Box[Box any]`: `Box.ty` resolved in the binder; #724), a field's projection (`type Box[A any]
struct{ A A }`: the store instance's binder `A'` is the value type's; #726), a name goose's renaming tables
give it (`loc`, printed `Loc`), names goose and proofgen write by themselves (`GoSlice`, `GoInterface`,
`GoMap`, `GF`, `IntoValTyped`, `TypedPointsto`, `false`, the generated instances' own binders `x`, `y`),
package types written out where the declaration does not name them (inferred type arguments, a promoted
method's signature), and the first component of the package's own namespace (`github_com`).

**Witness.** `type Box[Box any] struct{ X Box }`; `type Box[A any] struct{ A A }`; `type L[loc any]
struct{ A loc; B *loc }`; `type G[GoSlice any] struct{ ... }`; `func F[Elem any](xs MySlice) { G(xs) }`
with a package type `Elem` (each refused by Lean before, Code or GeneratedProof).

**Taken.** `glang.TypeParamName(p, i)` is `p#tp` for every parameter (a blank one keeps `_#tp<i>`, Case 60),
so the binders are `«p#tp»`, `«p#tp'»`: no Go identifier and no name goose writes otherwise contains `#`
(a blank field's projection is `_#<i>`), so no binder captures anything, whatever the package declares or
goose writes in the future. Before it, the axiomatized generic type's descriptor `opaque X.underlying : ∀
(K V : go.GoType), go.GoType` was printed with unquoted names (`GenericTypeExpr`), which a decorated name
(and a blank one, or one named like a Lean keyword) does not parse as: fixed in the commit before,
with a test (`xpkgalias/dep`'s `Opq[_ any, T any]`, `OpqKw[def any]`). Regenerating changes the type
parameters of every generic declaration (Perennial: 34 files outside goose's tests, `slices`, `maps`,
`sync`, `sync/atomic`, `iter`, `internal/sync`, the channel model, ...; etcd-grove: 48 files, 6012 lines,
each a rename), and no hand proof: Perennial's whole build and etcd-grove's (75049 jobs, at its pin with
these goose changes) pass unchanged; no hand-written Lean names a generated type parameter (`(T := …)`).
Cost: 0 goose branches, 0 semantics rules; one line of naming, four of quoting.

Tests: glang unit tests (every binder quoted and with `#tp`, all distinct, over the renaming tables,
keywords and blanks); `unittest/generics/captured_params.go` (own type and function name, fields named
like parameters in named and unnamed structs, an unnamed struct type shared by two declarations, a
package type mentioned through a call, a method signature, an inferred type argument and a promoted
method, `loc`, `GoSlice` and `github_com`); semantics tests `testGenericCapturedParams` and
`testGenericCapturedParamsDistinct`, proved.

**Not taken.** Renaming only the parameters that would capture (branch `goose-tparam-capture/2026-12-09`,
reviewed REWORK): it needs the list of names goose writes, generated from goose's string literals, and a
per-declaration analysis of what each declaration mentions; the review found a regression (an unnamed
struct type cached with one declaration's names) and three captures the analysis missed (inferred type
arguments, promoted methods, the own namespace), and the list held words of messages and missed nothing
only by luck of a sweep. A package-wide variant still needs the list. Inspecting the output and renaming
afterwards: two-phase. Qualifying every name goose writes instead: changes nearly every generated file.

**Why.** The user found the capture list ad hoc (the binders `x`, `y`, `l`, `v` especially), asked for the
breakage of decorating every parameter on etcd-grove, accepted changing existing proofs if needed, and,
none being needed, asked for it on a branch after #723's, explained to the maintainers for approval.

## Case 62 — ACCEPTED: a loop variable goose gives one copy per iteration is refused in a file before go1.22 (branch `goose-loopvar-version/2026-12-11`, issue #734)

**Symptom.** Translation wrong (unsound). Since a938c20b1, a loop variable the loop captures or takes the
address of (`loopVarEscapes`) gets one variable per iteration, in `forStmt` and `rangeStmt`. Go does that
only in files whose language version is go1.22 or later; in a module whose `go.mod` says `go 1.21` or
earlier, or in a file with a `//go:build go1.21` line, the iterations share one variable. goose read no
version, so it gave both the same translation: `testLoopVarCapture` (proved to return `true`) returns
`false` when its file says `//go:build go1.21`, and so do eight of the nine functions of `loopvars.go`.

**Witness.**

```go
//go:build go1.21

package p

func f() int {
	var fs []func() int
	for i := 0; i < 3; i++ {
		fs = append(fs, func() int { return i })
	}
	return fs[0]() // Go: 3; the translation: 0
}
```

**Taken.** Refuse: where `loopVarEscapes` holds and the variable's file's language version
(`types.Info.FileVersions`, which `go/packages` fills from the module's go line, overridden by a
`//go:build` line) is before go1.22, `ctx.unsupported` ("loop variable i is captured or its address taken,
and this file's language version go1.21 (before go1.22) shares it among the iterations"). A file with no
version (a package in no module: the standard library) has the toolchain's, at least go1.26 for goose; a
module with no go line is reported as go1.16 by `go list`, so refused. Cost: one map in `Ctx` computed
once per package, one helper called at the two places that already decide per-iteration allocation (the
siblings: there is no other), no new translation, no semantics rule; 3 negative tests (`for` and `range`
under `//go:build go1.21`, and a nested module `go 1.21`, added to `go.work` so that the test loads it).
No regenerated file changes (`etc/update-goose-new.py --goose-examples --models --proph --std-lib
--gokv`); etcd-grove's translated projects are all go1.22 or later except `proph` (go1.18, no loops).

**Not taken.** Translating one shared variable for such files, as goose did before a938c20b1: a second
translation of loops, selected by a context outside the loop, for code nobody translates today.

**Why it is the right shape.** Stuck is an acceptable answer: a construct goose does not give Go's
meaning is refused by a general rule. The refusal is keyed on the same condition that selects the
per-iteration translation, so every place goose relies on go1.22 loop semantics is covered.

**Sign-off.** Accepted by Upamanyu, 2026-12-11 (requested by etcd-grove, issue #734; relayed in
etcd-grove #91). (A Case 62 for #732 was drafted on branch `goose-typeswitch-default/2026-12-10`, which
never landed; #732's fix landed as PR #733 without a case, so this case takes the number.)

## Case 63 — ACCEPTED — restrict the portable model of amd64 archLog to matching reductions (branch `archlog-model`)

**Symptom.** The existing overlay allows every float64 result, even when the
assembly follows the portable algorithm exactly.

**Witness.** `math.Log(0.625)` gives the same bits on both paths. For
`math.Log(math.SmallestNonzeroFloat64)`, amd64 gives about -709.09 and the
portable body gives about -744.44 (golang/go#56600).

**Taken.** Guard the call to the translated `log` in the existing overlay.
Keep the arbitrary result for inputs outside the guard. One differential
test, no new translator branches or semantics rules.

**Why.** The assembly extracts a normal exponent directly, skipping subnormal
normalization. Its reduction comparison also includes equality at Sqrt2/2.
On the guarded domain the constants and arithmetic operations match.

**Sign-off.** The user approved the guarded overlay and requested that the
model comment explain the restriction.

## Case 64 — ACCEPTED — goose: a method value saves its receiver when it is made (branch `goose-method-value-receiver`, #758)

**Symptom.** Translation wrong (unsound). For an addressable `x`, `x.M` was the method of `&x`, whose
generated wrapper loads the receiver, or the embedded pointer or interface a promoted method goes through,
when the method is called. A method value, `defer x.M()` or `go x.M()` saw the writes made in between.

**Witness.**

```go
v := T{x: 1}; f := v.get; v.x = 2
f() // Go: 1; the model: 2

e := struct{ *T }{&T{x: 1}}; g := e.ptrGet; e.T = &T{x: 2}
g() // Go: 1; the model: 2, although ptrGet has a pointer receiver
```

**Taken.** `methodVal` selects the method's own receiver, as the Go spec defines a selector: the operand
after the implicit selections of embedded fields (with the helpers field selectors use), then its address
for a pointer receiver, or the value it points to for a value receiver. Calls, method values, `defer` and
`go` share it. The wrappers remain, for the method sets that interfaces use. Cost: one goose function
rewritten, 0 semantics rules, 0 negative tests, 16 semantics tests (14 proved in Lean); regenerated
translations; proofs lose the steps that unfolded the wrappers. A method value with a value receiver of a
nil pointer, which the wrapper accepted until it was called, is now stuck where Go panics: when it is made.
The other two tests, `testMethodValueNilPtr` and `testMethodValueNilEmbeddedPtr`, recover that panic in Go;
the model cannot recover a run-time panic, so they have no Lean proof.

**Not taken.**
* Load the receiver only when the method has a value receiver (the issue's suggestion): misses a pointer
  method promoted through an embedded pointer.
* The new translation for method values, `defer` and `go` only, with calls left as they were: correct, and
  116 changed lines in etcd-grove's translations instead of about 4,300, but two translations of one
  expression, chosen by the context it appears in.

**Why.** The user, choosing the uniform translation over the smaller diff: "i don't care much about
etcd-grove changes; that's fine. i care about having the code in Perennial/goose be clean and the right
thing."

## Case 65 — ACCEPTED (plan) — `==` of interfaces checks that the dynamic type is comparable (branch `iface-comparable`, #762)

**Symptom.** Unsound. `go_eq_interface` stepped to `CheckComparable i1.ty ;; ...`, which is a value: the
check was never applied, so it never ran. Struct `==` then stopped at the first field that differs.

**Witness.**

```go
type cmpList struct { n uint64; list []uint64 }
var a any = cmpList{n: 1}
var b any = cmpList{n: 2}
a != b // Go: panic "comparing uncomparable type"; the model: true
```

**Taken.** Apply the check (`CheckComparable i1.ty #()`), and complete its rules, which nothing had run:
`struct_is_comparable` unseals the field list as `go_eq_struct` does; it and `equals_array` ask for `⤳` of
the field or element type, which a named type has, instead of `⤳[under]`; and `unsafe.Pointer`, the one type
with a general `==` and no `CheckComparable` rule, gets one. Cost: 3 rules changed, 1 added, 0 goose changes.

**Not taken.** The first line alone: sound, but `==` gets stuck on interfaces that hold any generated struct.

**Left out.** `==` of arrays has no rule (incomplete; Case 72); a map key's check, `k == k`, can still miss an
uncomparable component behind a NaN field (Case 73).

**Why.** Siblings with one defect are fixed together (Case 9). The user approved the plan, to be prototyped
and sent as a pull request.

## Case 66 — ACCEPTED (plan) — `x op= y`, `x++` and `x--` evaluate the operands of `x` once (branch `goose-op-assign-once`, #765)

**Symptom.** Translation wrong (unsound). `assignOpStmt` and `incDecStmt` translated `x` twice, once to read
it and once as the target of the store, so a call in an index, a map key or a pointer ran twice, and the value
stored was computed from another location.

**Witness.**

```go
a, c := [2]int{100, 200}, 0
idx := func() int { r := c; c = c + 1; return r }
a[idx()] += 10 // Go: c == 1, a[0] == 110; the model: c == 2, a[0] == 210
```

**Taken.** The target's address (or its map and key) is bound once, as an assignment with several targets
already did: that code is now `bindLhs`, which both use, and which also gives the read of the bound target. A
variable has no operands, and its translation is unchanged. Cost: 0 semantics rules, 0 new kinds of target, 0
negative tests, 8 semantics tests, all proved in Lean; the statements with another target get a `let: "$l0"`.

**Not taken.** Binding only a target that contains a call: a smaller change to the translations, but a branch on
the syntax of `x`, and two translations of one statement.

**Why.** Each operand is translated once and referred to by name (Case 2). The user asked for the fix and the
pull request after seeing the plan.

## Case 67 — ACCEPTED (plan) — goose: a `select`'s channels and send values stay with their clauses (branch `goose-select-default-index`, #766)

**Symptom.** Translation wrong (unsound). `selectStmt` named each clause's `$ch%d` and `$v%d` by its index in
the statement, but bound them by the index in a list that leaves out `default`. When `default` was not the
last clause, the clauses after it used the next clause's channel, or an unbound name, or, in a nested
`select`, the outer one's channel.

**Witness.**

```go
var c0, c1 chan int; c2 := make(chan int); close(c2)
select {
case <-c0:
case <-c1:
default:
	select {
	default: // the model
	case <-c2: // Go
	}
}
```

**Taken.** The list of channels has an entry for every clause, nil for `default`, which the bindings skip.
Cost: one goose branch, 0 semantics rules, 0 negative tests, 4 semantics tests. The only translations that
change are the new tests': every other `select` has its `default` last, or none.

**Not taken.** Renumbering the clauses without `default`, with a struct for each clause's channel and value
(the issue's suggestion): the same meaning, a larger change.

**Siblings.** None: `switchStmt` and `typeSwitchStmt` look up a clause and its body by one index.

**Why.** The user asked for the fix and its pull request after seeing the plan: channels and send values
matched to their clauses, no change to existing translations.

## Case 68 — ACCEPTED (plan) — goose: `selectStmt` leaves the Go syntax tree alone (branch `goose-select-recv-copy`, #770)

**Symptom.** Translation wrong (unsound). For a clause `case v := <-e` or `case v = <-e`, `selectStmt` replaced
`<-e` in the syntax tree by a placeholder. `forStmt` and `rangeStmt` translate the body, then look in the same
tree for uses that make a loop variable per-iteration (`loopVarEscapes`), so they missed those in `e`.

**Witness.**

```go
var p *int
save := func(q *int) chan int { if p == nil { p = q }; return c } // c is closed
for i := 0; i < 2; i++ {
	select {
	case v := <-save(&i):
		_ = v
	}
}
*p // Go: 0; the model: 2
```

**Taken.** The placeholder goes in a copy of the assignment. Cost: 0 goose branches, 0 semantics rules, 0
negative tests, 4 semantics tests, all proved in Lean. No existing translation changes.

**Not taken.** Running `loopVarEscapes` before the body is translated: it fixes these two readers and leaves the
overwritten tree for the next one.

**Siblings.** None: no other code in `goose/` assigns to the syntax tree.

**Why.** The user asked for the fix and its pull request after seeing the plan: a copy instead of overwriting,
nothing else.

## Case 69 — ACCEPTED — goose: a package type goose renames is printed rooted (branch `goose-rooted-renamed-type`, #783)

**Symptom.** Translation wrong (refused by Lean, so incomplete, never unsound). A field `f`'s projection is
`f'`, and a type goose renames (`Type`, `Int`, `Val`) is printed with a `'` too. In a structure with a field
named like such a type of its own package, the projection captures the type in its own and every later field.

**Witness.**

```go
type Type interface{ M() }
type S struct { Type Type; Next Type } // structure S.t ... Type' : Type' ...: refused
```

`reflect.StructField` is such a struct.

**Taken.** `toLeanTypeP` prints a type of the package being translated whose Lean name ends in `'` as
`<package>.Type'`, as it prints another package's types. Cost: 1 goose branch, on the type's own name; 0
semantics rules, 0 negative tests; `unittest/data_structures.go` has the witness. The only other translation
that changes is `math/big`'s (`Int'`, 4 lines), which means the same.

**Not taken.** Rooting only inside a structure, or only when a field has the name: branches on context. Rooting
every type of the package: no branch, but it changes nearly every translation.

**Siblings.** None: a type goose does not rename has no `'`, and another package's type is rooted already.

**Why.** The type's name alone decides how it is printed, and a projection cannot capture a rooted name.
Reviewed and accepted by coordinator-E, 2026-12-28, at landing (trusted review of #783): the rule depends
on the type's name alone, so it is uniform (criterion 12), and it roots exactly the names a projection can
capture, since only a `ToIdent` renaming gives a type name a `'`; the only other translation that changes,
`math/big`'s `Int'`, names the same declaration.

## Case 70 — ACCEPTED (etcd-grove#102) — `strings.ToLower` translated in place of its opaque body (branch `strings-tolower`)

**Symptom.** Incomplete. `strings.ToLower` was a trusted function with an `opaque` body, about which nothing can be
proved. The reason given in `Code/strings.toml`: on a string that is not ASCII it calls `Map`, whose
`b.Grow(len(s)+utf8.UTFMax)` overflows for `len(s) > 2^63-5`, so a spec without a bound on the length would be false of
the translation.

**Witness.** `strings.ToLower("Ab")` returns `"ab"` in Go; in the model its result was unknown.

**Taken.** Translate the real code: `strings.ToLower` and `unicode.ToLower` move into their `translate` lists (`Map`,
`unicode.To` and `to` were translated already, for `ToUpper`), `TrustedCode/strings.lean` is deleted, and the outdated
comment goes, also where it excused `ToUpper`. The overflow is ruled out by the model of `len`: a string is no longer
than `maxAddr = 2^47` (Case 51, `wp_string_len_maxAddr`), so `len(s)+4` is at most `2^47+4`. Cost: one trusted model
less; 0 goose branches, 0 semantics rules, 0 negative tests.

**Not taken.** Keeping the opaque body with an axiom about it in each client; a bound on `s.length` as a premise of the
spec, which a caller with an arbitrary string cannot meet.

**Siblings.** `strings` has no other trusted function. `SplitN`'s spec had a premise on the length for the same reason;
it goes too.

**Why.** Closest case: 54 (translate the real code). The specs' pure functions are compared with Go's functions in
`docs/design/strings-map`.

## Case 71 — ACCEPTED (plan, etcd-grove#102) — `strings.Split` translated in place of its Go model (branch `strings-split`)

**Symptom.** Incomplete. `strings.Split` was a Go model (`goose/model/overlay/strings`), a loop over `HasPrefix` that is
stuck on an empty `sep`, where Go splits `s` into its UTF-8 sequences. The model was there because the real code's
`len(s)+1` (in `genSplit`) could overflow in the semantics.

**Witness.** `strings.Split("ab", "")` returns `["a", "b"]` in Go; the model was stuck.

**Taken.** Translate the real code: `Split` leaves the overlay and its `replaces` list. It is `genSplit(s, sep, 0, -1)`,
which was translated and proved already, for `SplitN`. The overflow is ruled out by the model of `len` (Case 51: a
string is no longer than `maxAddr = 2^47`). Cost: one trusted Go model less; 0 goose branches, 0 semantics rules, 0
negative tests. `Split`'s spec is unchanged; its proof is one call of `genSplit`'s spec. `TestSplit` and
`ExampleSplit` are no longer left out of `etc/model-tests.sh`.

**Not taken.** Extending `Split`'s spec to an empty `sep`: no caller needs it, and `SplitN`'s spec covers that case at
`n = -1`.

**Siblings.** The other models of the overlay (`IndexRune`, `EqualFold`, three methods of `Builder`) replace code goose
does not translate or the semantics has no rule for; they stay.

**Why.** Closest cases: 54 (translate the real code) and 70 (`ToLower`, the same outdated overflow). The specs' pure
functions are compared with Go's in `docs/design/strings-split`, also `Split` with `SplitN` at `-1`.

## Case 72 — PROPOSED — `==` of arrays compares their elements in index order (branch `go-eq-array`)

**Symptom.** Incomplete. `==` of two arrays was stuck: `ArraySemantics` had the rule for whether an array type is
comparable (`equals_array`) and none for the comparison (left out in Case 65).

**Witness.** `[16]byte{} == [16]byte{}` is `true` in Go; the model was stuck, and with it otel's `SpanContext.Equal`,
whose `TraceID` is a `[16]byte`.

**Taken.** One rule, `go_eq_array`, the sibling of `go_eq_struct`: a fold over the indices that compares the elements
with their type's `==` and stops at the first two that differ. The Go spec: "The elements are compared in ascending
index order, and comparison stops as soon as two element values differ (or all elements have been compared)." The
element type must be comparable, the premise of `equals_array`: Go does not compile the others, and `==` of
`[0][]int` would otherwise be `true`. Cost: 1 semantics rule, 0 goose changes, 1 negative test file. Two interface
elements of the same uncomparable type are the run-time panic (stuck), after a difference they are not reached, as in
gc (`array_compare.go`). `wp_go_eq_array` (proved) gives equality of Lean values where the elements' `==` is.

**Not taken.** A rule for element types whose `==` is equality of values: a pure result, but no `==` of arrays of
interfaces, structs or floats.

## Case 73 — ACCEPTED (plan, etcd-grove#102) — a map key's check visits every part of the key (branch `go-map-key-check`)

**Symptom.** Unsound. A map operation checked its key `k` by running `k == k` and dropping the result. `==` of structs
stops at the first field that differs, and a `NaN` differs from itself, so the check never reached an unhashable part
after one. (`==` of arrays, Case 72, would have had the same gap.)

**Witness.**

```go
type S struct{ f float64; v any }
m := map[S]int{}
m[S{math.NaN(), []int{}}] = 1 // Go: panic "hash of unhashable type []int"; the model inserted the entry
```

The same for a lookup or a delete, also in a nil or an empty map, and for the key in an interface.

**Taken.** The check follows gc's (`mapKeyError2` and `typehash`), which recurses on three kinds of types and does not
stop early: an interface's dynamic type must be comparable and its value is checked; every field of a struct is
checked; every element of an array is checked. The other comparable kinds are listed (`IsFlatKey`) and pass. The type
is checked apart from the value: `any([0][]int{})` panics. Cost: 1 rule replaced by 4, 1 class, 0 goose changes.
`SafeMapKey` says in addition that the key can be hashed (proved by stepping the check, by default); the map specs do
not change.

**Not taken.** Documenting the gap for arrays as it was for structs (`docs/KNOWN_LIMITATIONS.md`). coordinator-E: "fix
the key check, don't document the gap". A branch for blank fields, which gc skips: they always hold their zero value
(Case 14), which passes.

## Case 74 — ACCEPTED (reviewed, etcd-grove#102 8163765202) — reflect: a struct's own field by name (branch `reflect-fieldbyname`)

**Symptom.** Incomplete. `Value.FieldByName`, `Value.FieldByIndex` and `rtype.FieldByName` were unmodelled (stuck).

**Witness.** `reflect.ValueOf(struct{ A int }{1}).FieldByName("A")` returns the field in Go; the model was stuck.

**Taken.** Go's code, over the model's `Field`: `FieldByName` returns the struct's first own field of that name, and
"not found" for `""` or if the struct has no embedded field. Go then searches the embedded structs
(`FieldByNameFunc`); the model is stuck there, also where Go would answer "not found". `FieldByIndex` is Go's body.
A field promoted from an embedded struct never hides one of the struct's own, so the first loop's answer is final.
Cost: 3 methods of the Go model, 0 primitives, 0 goose changes, 0 semantics rules.

**Tests.** `fieldbyname_test.go`, against the real `reflect`: every field name of a corpus of structs, `""`, `"_"`,
missing names; shadowed, promoted (by value, by pointer, through a nil pointer), ambiguous and unexported fields; other
kinds of values. The model agrees or is stuck.

**Not taken.** The search through embedded structs (`FieldByNameFunc`: a breadth-first search with counts of
ambiguous names).

## Case 75 — ACCEPTED (reviewed, etcd-grove#102 8163765202) — reflect: `Type.AssignableTo` (branch `reflect-fieldbyname`)

**Symptom.** Incomplete. `rtype.AssignableTo` was unmodelled (stuck) in `reflect`'s model; `reflectlite`'s has it.

**Witness.** `reflect.TypeOf(x).AssignableTo(reflect.TypeOf(y))` for two values of one defined type is `true` in Go; the
model was stuck.

**Taken.** Go's method, over the model's `directlyAssignable` and `implements`, which `Value.assignTo` already uses:
the same body as `reflectlite`'s. A `nil` argument panics, as in Go. Cost: 1 method of the Go model, 0 primitives, 0 goose
changes, 0 semantics rules. The two functions stay stuck where they were: identical or same-kind unnamed types they do not
decide (channels, functions, structs, a defined type and its unnamed underlying type), and an interface assigned to
another interface.

**Tests.** `assignableto_test.go`, against the real `reflect`: every pair of a corpus of types, a `nil` argument, and the
pairs the rules single out (named and unnamed, channel directions, interface targets), each with whether the model decides
it. The model agrees or is stuck.

**Not taken.** `Implements` and `ConvertibleTo`, the siblings still unmodelled: no program here needs them.

## Case 76 — ACCEPTED (reviewed, etcd-grove#102 8164703597) — the model printer of `fmt` appends in the pieces Go appends (branch `fmt-doprintf-pieces`)

**Symptom.** Unsound, in the model; no proved triple is known to be wrong (below). `doPrintf`, the printer of the Go models of
`Fprintf`, `Errorf` and `Printf`, collected the output of the directives it formats in a string and appended it to the
printer's buffer with one append. Go's printer appends each run of text, each operand and each element of a slice on
its own. The contents of the buffer are the same, but an append that does not fit moves the buffer to a new array and
leaves the earlier pieces in the old one. `Fprintf` hands its buffer to `w.Write`, and the pool hands the printer out
again, so a writer that keeps the slice reads the old array. The single append is as old as the model printer's
buffer (`e417d45c0`, `91ddf36c4`, 2026-11-24). `91ddf36c4` was itself the fix of an aliasing gap: it made the buffer hold
what Go has appended by each method call, and did not consider a reallocation between two of Go's appends.

**Witness.** `goose/testdata/examples/fmtpieces`:

```go
fmt.Fprintf(k, "XXXXXXXX")         // k keeps the slice Write receives
fmt.Fprintf(discard{}, "ab%s", s)  // s of 128 KiB
string(k.saved)                    // Go: "abXXXXXX", 200 times of 200 (go1.26.11, go1.27.3)
```

The old model has two outcomes here, `"XXXXXXXX"` (another printer, or the one append does not fit) and, if its
append were to fit, `"abssssss"`; never Go's. `TestModelAlias` has 19 such cases: the old model fails 8 of them, the new one
none.

**What it let one prove.** No triple was proved for the program above, before or after. Today's specs hide the
difference: `fmt.writeSpec` and `io.writeSpec` make `Write` give back exactly the ownership it was lent, so a writer
that keeps the slice does not meet them (the documentation of `io.Writer` also forbids it: "Implementations must not
retain p"), and `pp.free` puts the buffer in the pool. A proof that steps through the translated bodies instead of using the
specs could in principle have excluded Go's outcome.

**Taken.** Superset of Go is the test for every directive.
* Exact pieces, where Go's code fixes them: a run of text, `%%`, a string, an integer (with its zero padding, also one too
  wide for the printer's `intbuf`: `fmtInteger` pads in the array it formats in), `%s` and `%q` of a `[]byte`, one append each;
  `%x` and `%X` of a `[]byte`, one append a byte (`fmtSbx`); `%v` and `%d` of a `[]byte` and `%v` and `%s` of a
  `[]string`, one append for each bracket, space and element.
* Any pieces, where the model does not format: from the first directive it does not follow (space padding, a precision,
  a bad verb, a missing argument, ...), `writeArbitrary` appends one or more arbitrary strings, as before.

The triples of `Fprintf`, `Errorf`, `Printf` and `Sprintf` do not change. Cost: 0 semantics rules, 0 goose changes.

**The same pattern elsewhere.** Looked for in the models that build output (`goose/model/overlay`, `TrustedCode`):
* `Sprintf`, `Sprint`, `Sprintln`, `Fprint`, `Fprintln` run Go's own code around the printer. `Sprintf`'s printer is Go's,
  translated, so its pieces are Go's, also for structs and maps (`printValue` over the models of `reflect` and
  `internal/fmtsort`, which write to no buffer). `doPrint` and `doPrintln` use `writeArbitrary`: any pieces.
* `strings.Builder`: only `copyCheck`, `String` and `Reset` are models, and none of them appends; the writes are Go's.
* `strconv.Append*`, `slices`, `bytes` (but `Compare`): translated. `bufio` is not translated.
* `log.Print*`: do nothing (`docs/KNOWN_LIMITATIONS.md`, "log").

**Not taken.** Arbitrary pieces everywhere: also a superset, and simpler to argue, but `Fprintf`'s exact output would then need a
model that chooses how to split a known string, where Go's code already says how.

## Case 77 — PROPOSED — `Fprintln`'s output is exact for strings and integers (branch `fmt-doprintln-pieces`)

**Symptom.** Incomplete. The model of `pp.doPrintln` appended arbitrary strings for the whole output, so no proof could say
what `Fprintln` writes, not even that a line ends with a newline.

**Witness.** `goose/testdata/examples/fmtprintln`: `fmt.Fprintln(r, "a", 12, "b c")` writes `a 12 b c` and a newline, and
the program panics otherwise; its proof needs the exact bytes. The real use is `net/http.Error`, which writes its
message with `Fprintln(w, error)`.

**Taken.** `doPrintln` is Go's, but for the printer of one operand (`printOperand`): an operand the model printer
formats exactly under `%v` (`formatArg`: the integers and strings, named types without methods included) is
appended as Go appends it, with one append; for any other operand the model calls what Go calls (`visitArg`) among
arbitrary strings, in any pieces. The spaces and the newline are Go's. The change makes the model claim more: it
excludes outputs Go does not give. No second formatter: `formatArg` is `Fprintf`'s. Cost: 0 semantics rules, 0
goose changes.

**Not taken.** The exact output of a `[]byte` or `[]string` operand: `Fprintln`'s spec does not say what they hold.
