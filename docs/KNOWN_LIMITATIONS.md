# Known limitations

Places where Perennial's model of Go is known to disagree with Go, or to fall short of
it, and that are not fixed yet. A verified program is only verified for the executions
the model has, so an entry marked **unsound** means a program with that behaviour can
verify while Go does something else; check a program against these before relying on a
proof of it.

Model assumptions (`assume`: overflows taken not to happen) are listed in `README.md`,
"Model assumptions", including the two known to be reachable (`append`'s new length with
zero-size elements, and `strings.Join`'s total length). They are not repeated here.

Each entry: what goes wrong, a Go witness, and where in the model it comes from.

## Platform

- **The model assumes gc on linux/amd64 (trusted assumption).** Every allocation lies in
  `(0, maxAddr]`, `maxAddr = 2^47` (`IsFresh`/`IsFreshBytes`, `GooseLang/Lang.lean`), which
  holds for gc's user address space on linux/amd64, and proofs use it to rule out address
  overflow (`unsafe.Slice`'s length check, `unsafe.Add`'s range) and to bound a string's
  length ("Allocation"). It is false on:
  - aix/ppc64: gc's heap hints lie above `0xa0<<52`.
  - linux/arm64 PIE and android: globals and `zerobase` load near `0xaaaa_xxxx_xxxx`.
  - s390x: the user address space (`TASK_SIZE`) is 2^64.

  There a proof can claim "no panic" for an `unsafe.Slice` that gc rejects. See
  `README.md`, "Platform".
- **`internal/sync.Mutex`'s read of `state` after its semaphore is an atomic load (linux/amd64
  only).** Go's `lockSlow` reads `state` with a plain load there; the reference implementation
  (`goose/model/overlay/internal/sync/mutex.go`) uses `atomic.LoadInt32`, which returns the same
  value on linux/amd64 (LOCK-prefixed writes, MOVL loads) but not on weaker memory models
  (arm64, ppc64), where the plain load may return an older value. Its other racy reads of `state`
  are arbitrary values, which holds on every platform.
- **Applying `math/big` proofs to default linux/amd64 builds requires trusting six assembly
  routines.** For example, adding two positive integers with `(*Int).Add` can call `addVV`.
  With `math_big_pure_go`, the build translated by `etc/update-goose-new.py` uses
  [Go wrappers](https://github.com/golang/go/blob/go1.26.11/src/math/big/arith_decl_pure.go)
  that call the corresponding `_g` functions. Without this tag, the
  [amd64 assembly](https://github.com/golang/go/blob/go1.26.11/src/math/big/arith_amd64.s)
  for `addVV`, `subVV`, `lshVU`, `rshVU`, `mulAddVWW` and `addMulVVWW` must have the
  same return values and memory effects on the inputs and aliasing patterns used by the proofs.
  Go 1.26.11's [arithmetic tests](https://github.com/golang/go/blob/go1.26.11/src/math/big/arith_test.go#L29-L36)
  compare all six against their Go counterparts.
  [TestAddMulVVWWNoADX](https://github.com/golang/go/blob/go1.26.11/src/math/big/arith_amd64_test.go)
  also forces the non-ADX path. These tests provide evidence for equivalence.
  The Lean proofs cover only the portable implementations.

## Blocking and deadlock

- **A goroutine that blocks forever spins forever in the model; Go's deadlock detector is
  not modelled (partial correctness, sound).** Go parks a goroutine that waits on a
  `sync.Mutex`, a semaphore (`WaitGroup.Wait`, `RWMutex`), a `sync.Cond` or a
  `primitive.Mutex`; the models spin instead (`goose/model/overlay/internal/sync`'s
  `runtime_SemacquireMutex`, `goose/model/overlay/sync`'s `runtime_Semacquire*` and
  `runtime_notifyListWait`, the spin lock `lock.lock` of
  `TrustedCode/github_com/goose_lang/primitive.lean`). They return in exactly the
  schedules where Go's return. When every goroutine is blocked, gc's runtime ends the
  program with the fatal error `all goroutines are asleep - deadlock!`; the model has no
  such step, so the program diverges. Perennial's specs are partial correctness, which
  says nothing about a program that never returns, so no proof is wrong; but a proof does
  not show that a program does not deadlock (or crash on the detector). Witness:

  ```go
  func main() {
  	var mu sync.Mutex
  	c := sync.NewCond(&mu)
  	mu.Lock()
  	c.Wait() // gc: fatal error: all goroutines are asleep - deadlock!
  }
  ```

  (the model spins in `runtime_notifyListWait` forever).

## Threads

- **No limit on operating-system threads (unsound).** gc ends a program that needs more than
  10000 threads (`runtime/debug.SetMaxThreads`) with `fatal error: thread exhaustion`, which
  `recover` does not stop. The model has goroutines but no operating-system threads, so a
  proof covers only the executions that stay below the limit. Ways to reach it are 10000
  goroutines blocked in system calls, and a garbage collection after `runtime.GOMAXPROCS(n)`
  with `n` large (38000 survives a collection, 40000 does not): a collection runs worker threads
  on a quarter of the processors. The count can also come from the environment, with no call:
  `GOMAXPROCS=65536 ./prog` dies the same way. The operating system can refuse a thread well
  below 10000: under a limit of 200 tasks, 500 goroutines in system calls end the program with
  `failed to create new OS thread (have 201 already; errno=11)` and `fatal error: newosproc`.
  Witness (go1.26.11 and go1.27.3, linux/amd64):

  ```go
  var sink []byte

  func main() {
  	runtime.GOMAXPROCS(1 << 16)
  	for i := 0; i < 1000; i++ {
  		sink = make([]byte, 1<<20)
  	}
  	println("done") // gc: fatal error: thread exhaustion, before this
  }
  ```

## Maps

- **Entries added during `range` are not produced (unsound).** Go may or may not produce
  an entry added while ranging over a map. The model produces one only if it gets the id
  of an entry not yet reached (a key deleted and re-added, for value-equality keys), and
  then always produces it (`map.forRange`, `Golang/Defn/Map.lean`). A program whose
  correctness depends on an added entry never being produced, or on a deleted-and-re-added
  key being skipped, can verify while gc does otherwise.

## Nil pointers

- **Field and element addresses through nil do not panic (unsound).** `&p.f`, `&a[i]` and
  slicing through a nil pointer are defined in the model (`structFieldRef_step`,
  `Golang/Defn/PostLang.lean:424-429`, with its FIXME; `index_ref_array`, `slice_array_step`,
  `fullSlice_array_step_pure`, `Golang/Defn/Array.lean:92,141,150`), while Go panics. So
  `p.z` with `p` nil and `z` of zero size loads a value where Go panics. Likewise goose
  translates the address of `*p` as `p` (`exprAddr`, `goose/goose.go`), so `&*p` with `p` nil
  is nil, and `(*p).M()` or `f := (*p).M` with a pointer method `M` gets a nil receiver, where
  Go panics (`p.M()` does not). The fix makes every pure step through a field address need
  `l ≠ null`, so it touches many proofs, and gives `&*p` a nil check.
  (mit-pdos/perennial#638, item S9b.)

- **A nil dereference is stuck, not recoverable (incomplete, sound).** Loading or storing
  a struct through nil is a run-time panic, `Panic "nil pointer dereference"` (`load_struct`,
  `store_struct`, `Golang/Defn/PostLang.lean`), which never unwinds; a primitive value's load or
  store at nil has no step (`load_primitive`, `store_primitive`). So a proof shows both
  unreachable, even under a `recover()`, which catches it in Go. Witnesses: semantics
  `testMethodValueNilPtr`, `testMethodValueNilEmbeddedPtr` (`method_values.go`), which pass
  in Go and have no Lean proof.

- **Calling a nil function does not panic (unsound).** A nil function value is
  `func.nil`, a lambda whose body is `Poison` (`GooseLang/Lang.lean:381`), and goose
  translates a call of a function value to a plain application. So the call returns
  `Poison` where Go panics, and a call whose result is discarded continues:

  ```go
  var f func()
  f() // Go: panic "invalid memory address or nil pointer dereference"; the model continues
  for range (func(func() bool))(nil) {} // the same: the loop ends with no iterations
  ```

  Fix: make the application of `func.nil` stuck (a nil check in the translation of a
  call of a function value, or a stuck body for `func.nil`). (mit-pdos/perennial#638,
  item S9a.)

## Predeclared functions

- **`min` and `max` with other than two arguments have no rule (incomplete, sound).** Go
  allows one or more arguments (spec, "Min and max": `min(x)`, `max(x, y, 10)`). goose emits
  `FuncResolve go.min [t, …]` with one type per argument (`goose/goose.go:1028-1040`), but
  the semantics unfolds `min`/`max` only at two (`min_unfold`/`max_unfold`,
  `Golang/Defn/Predeclared.lean:1273-1278`; `min.impl`/`max.impl`, lines 38-46, are closures
  only at two), so `functions go.min [t]` is unspecified and a proof cannot get past such a
  call. A rule at every arity made the semantics inconsistent (#718); the regression test is
  `Perennial/Tests/MinMaxArity.lean`. Workaround in the Go code: nest two-argument calls
  (`max(max(x, y), 10)`).

## Defer

- **A panicking deferred function skips the rest of the chain (unsound).** `defer`
  links each deferred function to the previous ones as `$f #() ;; $oldf #()`
  (`deferStmt`, `goose/goose.go`), so if `$f` panics the functions deferred before it,
  including a `recover()` or an unlock, never run. Go runs every remaining deferred
  function, and a later `recover()` catches the new panic:

  ```go
  func H() int {
  	defer func() { recover() }()
  	defer func() { panic("x") }()
  	return 5
  }
  func Caller() (r int) {
  	defer func() { if recover() != nil { r = 42 } }()
  	return H()
  }
  // Go: Caller() == 5; the model: H panics, and Caller returns 42
  ```

  The same holds for a deferred function that panics while the function is already
  panicking. Fix: run `$oldf` also when `$f` panics, with `$f`'s panic replacing the
  current one. Found 2026-10-26 by the trusted-base review of the range-over-func change.

- **A function that calls `recover()`, deferred dynamically or called directly, is
  unprovable (incomplete).** A function or method `F` whose own body calls `recover()`
  is translated only as `F'deferred`, which takes the cell `recover()` reads; `defer
  F(...)` calls it when `F` is a function or a method of a concrete type (`deferStmt`,
  `goose/goose.go`). The ordinary `F` keeps its name and its method-set entries, but
  has no declaration and no `FuncUnfold` or `MethodUnfold`, so a direct call, or a
  `defer` of `F` as a function value, a method value or an interface method, reaches a
  function the proof knows nothing about. Go recovers in such a `defer`, and its
  `recover()` returns `nil` in a direct call:

  ```go
  func (c *T) catch(x *int) { if r := recover(); r != nil { *x = 1 } }
  func F() (x int) { f := c.catch; defer f(&x); panic("p") } // Go: 1; the model: unprovable
  func G() { c.catch(new(int)) }                             // Go: returns; the model: unprovable
  ```

  Goose translates these programs instead of refusing them. A refusal would also reject
  a package that only mentions `F` as a value or a method-set entry, for example a type
  with a recovering method that satisfies an interface. The proof then cannot use such a
  call, so the translation is sound. The unittest gold `recover_deferred.go`
  (`deferMethodValue`, `deferInterfaceMethod`, `directCall`) shows the shapes.

  Fix, if a program needs it: model the goroutine's panic state and the deferred call
  that is running in the semantics, instead of passing the cell.

- **`panic(nil)` is stuck (incomplete, sound).** Since Go 1.21, `panic(nil)` panics with
  a `*runtime.PanicNilError` (with `GODEBUG=panicnil=1`, with `nil`); the model makes it a
  run-time panic (`panic.impl`, `Golang/Defn/Predeclared.lean`), so a proof shows it is
  unreachable, even under a `recover()`. Witness: semantics `panic_nil.go`.

## Evaluation order

- **The model fixes one evaluation order, which is not always Go's (unsound).** Go
  evaluates the calls, method calls, receives and `&&`/`||` of an expression, assignment
  or return in lexical left-to-right order, and leaves the order of everything else
  (variable reads, indexing, pointer loads) relative to them unspecified; gc and
  `gc -race` can differ. goose translates every construct in one fixed order, so where Go
  leaves the order open the model has only one of Go's executions, and in some places it
  contradicts the spec's order. A known instance: a call evaluates its arguments before
  the function value (`callExprPrelude`, `goose/goose.go`), in a plain call, `defer` and
  `go`:

  ```go
  getF()(arg()) // Go: getF is called, then arg; the model: arg, then getF
  ```

  This is accepted as a known limitation and is not being fixed: a program whose
  correctness depends on the order between such events is outside what a proof covers.
  A review or a fix of another construct should not report a divergence from Go's order
  that goose already has as a finding, nor propose fixing one; one is worth an entry
  here only if it is a new kind (not an instance of "goose picks one order"). A change
  that alters the order of an existing translation is still reported: the orders goose
  implements and tests (an operand evaluated once, Case 2 of
  `.agents/skills/fix-semantics/examples.md`; `testSelectSendOrder`;
  `testAssignLhs*First`) must not regress.

## Allocation

- **No limit on allocation size (unsound).** gc refuses an allocation above `maxAlloc`
  (2^48 bytes). A `make`, an `append` or `internal/bytealg.MakeNoZero` (`strings.Builder`'s
  growth) panics (`makeslice`, `growslice`, `panicmakeslicelen`). A `new`, an
  escaping variable or a composite literal of a larger array type ends the program with
  a fatal, unrecoverable "out of memory": `p := new([1<<46]int64)` gives `runtime: out of
  memory: cannot allocate 562949953421312-byte block`. The model lets all of these
  succeed. Array types are bounded only by Go's maximum length (`[1<<63 - 1]struct{}` is
  valid; a length of `2^63` or more is not a Go type, and reaches `AngelicExit`). A size
  check needs the layout table, which R1 of `docs/design/unsafe-memory.md` adds for plain
  types only.
- **Strings are no longer than the address space (trusted assumption).** `len(s)` of a
  string longer than `maxAddr` bytes is an `AngelicExit` (`internal_string_len_step`,
  `Golang/Defn/String.lean`). The Go spec bounds a string's length only by `int`. On gc
  linux/amd64 no string goose translates is longer: its bytes are in memory, gc's arena
  hints all lie below `maxAddr` (`runtime/malloc.go`), and the kernel's default mmap window
  is 47 bits, so `strings.Repeat("a", 1<<47+1)` and `string(make([]byte, 1<<47+1))` end with
  a fatal `runtime: out of memory: cannot allocate 140737492549632-byte block` whatever the
  RAM, and `strings.Repeat("a", 1<<48+1)` panics with `makeslice: len out of range`. The
  exception is `unsafe.String`: `unsafe.String(&b[0], 1<<50)` runs in gc and has length
  `2^50`. The model's `unsafe.String` (`unsafe.Semantics.string_unfold`,
  `Golang/Defn/Unsafe.lean`) is stuck unless the string ends in `[0, maxAddr]` (below), and loads
  each of its `n` bytes from memory, stuck at the first cell that is not an allocated byte, so
  it never builds a string longer than `maxAddr`; goose refuses `unsafe.StringData`. The model's string `+` is unbounded (a doubling loop that gc ends with a
  fatal out of memory runs on in the model), so such a run reaches this exit at its next
  `len`. A heap byte slice gets the same bound from allocation (`IsFresh`), not from an exit.
  Approved by Upamanyu on 2026-11-24 (`.agents/skills/fix-semantics/examples.md`, Case 51).
- **Out of memory is outside the model.** The heap is bounded: every allocation lies in
  `(0, maxAddr]`, `maxAddr = 2^47` (`GooseLang/Lang.lean`; valid only for gc on
  linux/amd64, "Platform" above). When no free range is left, an allocation steps to itself forever
  (`AllocOOMS`, `AllocBytesOOMS`), so a proof covers only the executions that do not run out
  of memory, where gc ends the program with a fatal error.

## Garbage collection and finalizers

- **No garbage collector, so no finalizer or cleanup ever runs (unsound).** GooseLang
  never frees an allocation, and `runtime.SetFinalizer`/`runtime.AddCleanup` are names
  only (a call is stuck); the models that stand for Go code registering one leave the
  registration out. Go's runtime runs them once an object is unreachable,
  and the standard library uses them to release operating-system resources: `os`'s
  `newFile` closes the descriptor of a `*File` dropped without `Close` (releasing its
  `flock` locks and its descriptor number), and `net`'s `netFD` closes a dropped
  connection or listener (freeing its address). The models of the extensions (the file
  and network extensions, and the Go models of `os` and `net` over them) keep such a
  descriptor open forever, so the model lacks Go's executions in which the release
  happens: after a dropped listener, a second `Listen` at the same address can succeed
  in Go but always fails in the model (`EADDRINUSE`); after a dropped locked file, a
  second `flock` can succeed in Go but always fails in the model. A program that
  misbehaves only when the release has happened (it panics when the second `Listen`
  succeeds) can verify. Witness (go1.26.11 prints `second listen at the same address
  succeeded: true <nil>`; with `runtime.KeepAlive(l)` after the second `Listen`, it
  fails with `bind: address already in use`):

  ```go
  func main() {
  	l, err := net.Listen("tcp", "127.0.0.1:20123")
  	if err != nil {
  		return
  	}
  	_ = l
  	l = nil
  	for i := 0; i < 5; i++ {
  		runtime.GC()
  		time.Sleep(10 * time.Millisecond)
  	}
  	l2, err := net.Listen("tcp", "127.0.0.1:20123")
  	fmt.Println("second listen at the same address succeeded:", l2 != nil, err)
  }
  ```

  The same with `os.Create` and `syscall.Flock(fd, LOCK_EX|LOCK_NB)` on a dropped `*File`
  and a second descriptor of the file: go1.26.11's second `Flock` returns `nil`. A fix
  needs either a premise on the environment (the program never drops an open
  descriptor) or a semantics in which an unreachable object's finalizer may run; neither
  is chosen yet (no verified program depends on the release).

## Struct types

- **Unexported field names are not qualified by package (unsound).** Go keeps apart
  `struct{ a int }` from two packages: `p.Mk() == q.Mk()` is false when each returns
  `struct{ a int }{}` from its own package, and the model has one type (so does a type
  assertion between them, and `atomic.Value`'s check that a stored value keeps its dynamic
  type, `TypeOfEq`). Refusing such
  types would reject common code (`struct{ mu sync.Mutex; … }`); modelling it means
  qualifying field names everywhere.
  Conversions inherit it: the model converts between `struct{ x int }` of two packages, and
  between pointers to them (`is_convert_underlying_same`, `convert_pointer_same_underlying`,
  which `reflect`'s `ConvertAt`, an operation of the reflection extension
  `GooseLang/Ext/Reflect/Impl.lean`, reaches at run-time types), where Go rejects the conversion:
  ```go
  // package p: type T struct{ x int }; func Mk() any { return struct{ x int }{} }
  // package q: type U struct{ x int }
  _ = q.U(p.T{})           // compile error in Go (p.T's and q.U's fields are different names)
  ```
  `reflect.ValueOf(p.Mk()).Convert(reflect.TypeOf(q.U{}))`, where Go panics, is stuck: `Value.Convert` is
  names-only.
  No proof reaches the gap (static conversions type-check, so goose never emits one between such
  types; the reflection proofs do not convert such values). Goose would qualify unexported field
  names (with their package) when a proof needs it. The same root cause as the type-assertion
  gap reported on etcd-grove#40 (such anonymous struct types are one type in Lean); found with
  the `Convert` narrowing of etcd-grove#59.
- **`error` and `interface{ Error() string }` are one type (unsound).** In Go they are
  different types (`error` is a predeclared defined type); the model has one
  (`go.error` is `InterfaceType [Error() string]`), so a type assertion between types that
  differ only there succeeds, and so does `TypeOfEq`; `reflect.TypeOf`'s identity (tokens are
  compared by `==` of their dynamic types) inherits it:
  ```go
  var e any = (*error)(nil)
  _, ok := e.(*interface{ Error() string }) // Go: false; the model: true
  _ = reflect.TypeOf((*error)(nil)) == reflect.TypeOf((*interface{ Error() string })(nil)) // Go: false; the model: true
  ```
  A method signature is compared the same way, so a type whose method returns
  `interface{ Error() string }` implements an interface whose method returns `error`, in a type
  assertion and in `reflect`'s `implements` (`Type.AssignableTo`, `Value.Set`):
  ```go
  type I interface{ M() error }
  type T struct{}
  func (T) M() interface{ Error() string } { return nil }
  _, ok := any(T{}).(I)                                   // Go: false; the model: true
  _ = reflect.TypeFor[T]().AssignableTo(reflect.TypeFor[I]()) // Go: false; the model: true
  ```
  Conversions inherit it: a composite type that names `error` is the same Lean type as the one
  that names `interface{ Error() string }` there, so `convert_same`, `is_convert_underlying_same`,
  `convert_pointer_same_underlying` and the channel rules convert between them, which
  `reflect`'s `ConvertAt` reaches at run-time types:
  ```go
  type E = interface{ Error() string }
  _ = []E([]error{})       // compile error in Go; also **error, map[int]error, func() error
  _ = (<-chan E)(make(chan error))                          // compile error in Go
  // reflect.ValueOf([]error{}).Convert(reflect.TypeOf([]E{})): Go panics; stuck here (`Value.Convert` is names-only)
  ```
  The type-assertion part predates `reflect`'s model. The conversion part is reached only through
  `ConvertAt`, which builds conversions from run-time types: goose emits only conversions that
  type-check, so no static conversion is between such types. The fix, `error` as a named
  predeclared type, is its own semantics change, to make if a reflect-using proof needs
  conversions through `error`-typed composites.
- **Reflection on fields reaches both gaps above (unsound).** `Value.Field(i).Type()` compares, and
  `Value.Field(i).Interface().(T)` asserts, a field's type as the model identifies it: a field of type
  `struct{ x int }` of one package has the type of that name of another, and one of type `error` that
  of `interface{ Error() string }`.
- **Conversions that involve struct tags are stuck (incomplete, sound).** Every field
  declaration carries its tag (`go.field_decl.Field name type tag`, empty when absent;
  `go.FieldDecl name type` is the untagged shorthand), and goose writes the tags of an unnamed
  struct type's fields, so ``struct{ A int `json:"a"` }``, `struct{ A int }` and
  ``struct{ A int `json:"b"` }`` are three types, as in Go. A defined struct type's underlying
  type is written without its tags, and there is no rule for Go's "identical underlying types
  if tags are ignored" (spec, "Conversions"), so these conversions, legal in Go, are stuck:
  ```go
  type T struct{ A int }
  x := struct{ A int `json:"a"` }{1}
  _ = T(x)                           // Go: allowed; the model is stuck
  type U struct{ A int `json:"a"` }
  _ = U(x)                           // Go: allowed (identical underlying types); stuck
  _ = struct{ A int }(x)             // Go: allowed (ignoring tags); stuck
  ```
  Conversions between defined types (`T(u)` for `u` of type `U`) and from untagged struct
  values are unaffected. A rule converting modulo tags would be added when a proof needs one.
- **A struct type literal with embedded fields has no known method set.** In Go,
  `struct{ T }` has the methods promoted from `T`:
  ```go
  var i any = struct{ msValRecv }{msValRecv{x: 4}}
  _, ok := i.(msGetter) // Go: true; the model does not decide it
  ```
  goose emits method sets only for the named types a package declares
  (`T.TypeAssumptions.method_set`, `Golang/Defn/MethodSet.lean`), so `methodSet` is
  unconstrained for such a type and neither outcome is provable. Values of a struct type
  literal with fields do not step either (they have no `TypeRepr` and no field accessors), so
  the semantics test `testMethodSetUnnamedStruct` has no proof.

## `unsafe` and layouts

- **Pointers outside their allocation are not checked (unsound, accepted).** `unsafe.Add`
  and `unsafe.Slice` are pure arithmetic (`unsafe.Semantics`, `Golang/Defn/Unsafe.lean`).
  Go makes a pointer outside its allocation invalid, past-the-end included, and gc's garbage
  collector can stop the program with a fatal, unrecoverable "found bad pointer in Go heap"
  when it finds one, even if the program never dereferences it. The model has no such
  failure, so a verified program that forms such a pointer (`unsafe.Add(p, len)`, or a
  reslice of an `unsafe.Slice` that reaches past the allocation) can still crash in gc.
  Accesses through such a pointer are still stuck where no cell exists (R2 of
  `docs/design/unsafe-memory.md`), and an `unsafe.Add` whose result leaves the heap's range
  `[0, maxAddr]` is stuck (so the model never wraps an address, where gc would). The owner's decision of 2026-10-29: "If the real
  program runs into that problem, it'll be very obvious".
- **`unsafe.Slice` and `unsafe.String` ending past `maxAddr` are stuck (Go returns them).**
  gc's `unsafe.Slice(p, n)` (and `unsafe.String`) panics with "len out of range" only when
  `p + n·size` passes `2^64`; it returns a slice that ends anywhere up to `2^64`. The model
  (`«unsafe».sliceOf`, `Golang/Defn/Unsafe.lean`) is stuck where Go panics (`n < 0`, a nil `p`
  with `n ≠ 0`), as for every run-time panic, and also when `n > maxAddr / size` or
  `p + n·size > maxAddr`, so for a slice ending in `(maxAddr, 2^64]`, where nothing is
  allocated: `unsafe.Slice(&b[0], 1<<50)` returns a slice in gc (whose elements past `b` are
  invalid memory) and is stuck in the model. Stuck means no step: the `Panic` there is
  `PrimOp0.PanicOp`, which never unwinds, so a `recover` around the call does not make it
  return (`Perennial/ProgramLogic/PanicStuckTest.lean`). The model is less defined than Go
  there, never different; a program has a proof only where its slices end in the address
  space, and gives up nothing but slices over memory that cannot exist.
- **`unsafe.String` makes its bytes read-only for good (stuck where Go is not).** gc's
  `unsafe.String(p, n)` shares the `n` bytes at `p`; the string is immutable only while
  nothing writes them, and once the string is dead the program may reuse them. The model
  (`unsafe.Semantics.string_unfold`, `Golang/Defn/Unsafe.lean`) copies the bytes into the string
  and leaves a reader on each of them for good (`StartRead` with no `FinishRead`, as
  `strings.Builder.String`'s Go model does), so every later store to them is stuck, live
  string or not:

  ```go
  buf := []byte("ab")
  s := unsafe.String(&buf[0], len(buf))
  println(s)
  buf[0] = 'x' // fine in gc (s is dead); stuck in the model
  ```

  The model is less defined than Go there, never different: a store Go makes visible through a
  live string (`s` would read `"xb"`) is stuck too. A program that reuses the buffer has no
  proof; one that writes the bytes only before the call verifies.
- **Package-variable layout is the same on every machine and every incarnation (unsound,
  accepted for now; perennial#721).**
  - **The model:** a package variable's address is `globalAddr`
    (`GoSemanticsFunctions`, `Golang/Defn/PostLang.lean:61-62`, reached through `go.Semantics`),
    and `GlobalVarAddr v` steps to `#(globalAddr v)` (`PostLang.lean:422`). A distributed top-level
    theorem fixes one `go.Semantics` for all its machines, and a crash keeps it, so every machine and
    every restart places each package variable at the same address, and in the same relative layout.
  - **gc:** the relative layout is fixed within one binary, but it differs between binaries. The
    linker removes unreferenced variables and packs the rest, so different `main`s, versions or build
    flags lay variables out differently. Under `-buildmode=pie` the absolute addresses also change
    on every run.
  - **How a program observes it:** a pointer moved past the end of one variable, compared with
    another variable's address. `unsafe.Add(unsafe.Pointer(&G), 8) == unsafe.Pointer(&H)` is
    `decide (globalAddr G +ₗ 8 = globalAddr H)` in the model, which is the same on every machine,
    whereas in gc it depends on each binary's link. So two programs that exchange this bit and panic
    when they disagree verify, but one of them panics in gc (go1.27.3 on linux/amd64, witness in
    #721).
  - **Not observable today:** numeric addresses. `uintptr` conversions are arbitrary
    (`Predeclared.lean:905-906`), pointers can't be read as bytes, `fmt`'s `%p` and `reflect`'s
    address accessors expose nothing, and no extension carries a `Loc`.
  - **The invariant later rules must keep:** no rule may expose a `Loc`'s numeric value (a
    deterministic `uintptr` conversion, `%p`, `reflect.Value.Pointer`/`UnsafeAddr`, a byte view of a
    pointer) until `globalAddr` is per machine and per incarnation. With such a rule, the gap would
    reach absolute addresses, and so restarts and ASLR.
  - **The fixes** (per-machine `globalAddr`, or allocation provenance for pointer arithmetic) are
    discussed in #721.
- **Misaligned atomics are assumed not to tear (unsound, assumed).** The integer atomics
  (`LoadBytes`, `SwapBytes`, `AddBytes`, `CmpXchgBytes`, `GooseLang/Lang.lean`) act on their
  bytes in one atomic step at any address; alignment is not checked, so that typed points-tos
  need none and views over byte memory can use them. gc's `LOCK`ed read-modify-writes stay
  atomic on a misaligned address (a split lock), but its atomic loads and stores are plain
  `MOVQ`/`MOVL`, which can tear across a cache line, so `atomic.LoadInt64` racing with
  `atomic.StoreInt64` on `(*int64)(unsafe.Pointer(&buf[1]))` can read a mix of both values.
  A misaligned read-modify-write can also fail outright: it is a split lock, which Linux's
  `split_lock_detect` throttles (`warn`, the default) or kills with `SIGBUS` (`fatal`); the
  model has neither. For example,

  ```go
  buf := make([]byte, 16)
  atomic.AddInt64((*int64)(unsafe.Pointer(&buf[1])), 1) // an atomic add in the model
  ```

  is provable in the model, but in gc it is a split lock when the 8 bytes cross a cache line,
  and an atomic load of the same address racing with a store can tear. Only `unsafe` can make
  a misaligned integer (a view over byte memory); Go lays out every typed integer at its
  alignment. Proofs must not rely on atomics at addresses they cannot show aligned. The
  owner's decision of 2026-10-29 (assumption A5 of `docs/design/unsafe-memory.md`).
- **Mixed-width atomics are not stuck (unsound, assumed).** Atomics of two widths on the
  same bytes (`atomic.AddUint64(&u, 1)` and `atomic.AddUint32((*uint32)(unsafe.Pointer(&u)),
  1)`) get sequentially consistent byte semantics, which Intel does not promise when they
  are concurrent (assumption A3 of `docs/design/unsafe-memory.md`).

## `reflect`

`reflect` is a whole-package Go model (`goose/model/overlay/reflect`, from the real files) over
the reflection primitives of `internal/reflectcore` (`TrustedCode/internal/reflectcore.lean`,
the operations of the reflection extension `GooseLang/Ext/Reflect/Impl.lean`).

- **Much of `reflect` has no behaviour (incomplete, sound).** What is translated is `translate` in
  `Perennial/Code/reflect.toml` less its `!` entries, over the primitives above. The rest is
  names-only (`unmodelled.go`): a call has no semantics, so no proof gets past it.
  - `Value.Field` gives an exported field, and an unexported one only of the types
    `go.privateFieldsSeen` lists (`GooseLang/Ext/Reflect/Impl.lean`): `sync/atomic.Value`. A Go model
    may fill the unexported fields of a struct with other values than Go's (`strings.Builder.addr`
    after `Reset`, the `abs` of a zero `crypto/rand.Int`), which only reflection shows. So `%v` of
    any other struct with an unexported field is stuck, unless a method of the operand prints it, and
    so is `%v` of a struct that embeds an unexported type. To add a type, compare what every function
    that writes its fields leaves in them, in Go and in the models, and test it as
    `TestAtomicValueField` (`goose/model/reflect/harness/diff/private_test.go`) does.
  - `Value.Field` is also stuck on a blank field, on a field whose name's first byte is not ASCII, and
    on a field of a struct that an interface holds directly (one pointer-shaped field and otherwise
    zero-size ones: `struct{ M map[K]V }`) and that is not in memory. `Value.Len` is stuck on channels
    and strings, `Value.Index` on arrays and strings.
  - `MapIter`, `Value.MapRange`, `Value.MapKeys` and `Value.MapIndex` are names-only.
    `internal/fmtsort.Sort` (`fmt`, `text/template`) reads the entries with one `range` loop
    (`reflect.MapEntries`, an addition of the model). Its comparison of two keys is stuck on pointers,
    on two non-nil channels, on complex numbers, on arrays, on two
    non-nil interface values, and on structs in which it reaches such a field, an unexported or a
    blank one, or any field if the struct is held directly (`struct{ P *int }`). So `Sort` is stuck on most maps of two or more such keys.
  - `Type.Field` gives a field's name, type, index and whether it is embedded, exported or not. The
    package path of an unexported field, the tag and the offset are arbitrary. `Index` points into one
    read-only table for a field below 256, as in Go, so results with the same index share
    `&Index[0]`; a write to it is stuck (Go: a fatal fault). It is stuck on a name
    whose first byte is not ASCII, and on a type that is not a struct (whose panic names the type).
  - `Type.String` is names-only, so `Type.Elem` of a type with no element (real: `panic("reflect:
    Elem of invalid type " + t.String())`) does not reach its panic.
  - `valueMethodName` is names-only (real's walks the stack with `runtime.Callers`; `reflect`
    does not import `runtime`, whose initializer is not modelled), so the panics of
    `flag.mustBe`, `mustBeExported` and `mustBeAssignable` are not reached either. The panics
    with a literal method name (`Value.IsNil` and `Value.Elem` of a wrong kind, `Value.Type` and
    `Value.Interface` of the zero Value) are modelled.
  - Method values (`flagMethod`, from `Value.Method`) are not modelled: `Value.Type` and
    `Value.Interface` of one are stuck.
  - Reflection on `reflect`'s own `Type` values is stuck: real's are `*rtype` pointers, the
    model's are `rtype` structs, so `TypeOf` and `ValueOf` of one (`TypeOf(TypeOf(0))`, or
    `Elem` of an interface holding one) call `gomodel.Stuck` rather than report the model's
    kind.
- **A struct that a Go model declares differently has the model's fields (unsound outside
  Perennial).** `Type.Kind`, `Value.NumField` and the rest of what reflection says of a type (the
  names and types of its fields) come from the model's declaration, whether or not a field is read:
  `%v` prints a struct that a model empties as `{}`.
  `go.layoutModelled` guards the types Perennial's own models redeclare; it is one list, generated here,
  so it does not name the types that the models of another repository redeclare. For a model that
  leaves one blank field of `log/slog.Record`:
  ```go
  reflect.ValueOf(slog.Record{}).NumField() // 7 in Go, 1 in the model
  ```
- **A model must fill exported fields as Go does (assumed).** `Value.Field` gives them whatever the
  type, also of an unexported type that a program holds only in an interface.
- **A reflective read of an `atomic.Value` that races with its first `Store` (unsound).** Go's first
  `Store` (or `Swap`, `CompareAndSwap`) writes the interface in the field `v` in three steps: a marker
  as the type word (`firstStoreInProgress`), the data word, the type word. The model's changes `v` in
  one step, and a plain load of `v` beside it is not stuck. So a racing print, a data race in Go, gives
  nil or the new value in the model, where Go takes the marker, the address of a byte, for a type:
  it can print another value, or crash.
  ```go
  var a atomic.Value
  go a.Store(map[string]bool{})
  _ = fmt.Sprintf("%v", &a) // the model: &{<nil>} or &{map[]}; Go can also print, say, &{true}
  ```
  `Value.Field`, which `%v` calls, makes the marker visible. Without reflection a program can still
  copy the `Value` during that store: `Load` on the copy returns nil for the marker, but `==` of two
  such copies can crash, and a copy can pair the new type word with a stale data word. A proof must
  show that no first store runs beside the print or the copy. Later stores change only the data word, to a value of the same type.
- **`==` on `Value`s that hold indirect values is false where gc may say true (sound).** gc's
  `Value ==` compares the implementation's fields, and for a value stored indirectly (a type that
  is not one pointer word: not a pointer, map, channel, func or unsafe.Pointer, a one-element
  array of one, or a struct whose last field is one and whose other fields are zero-size) the
  data pointer depends on gc's allocation: two `ValueOf(x)` of the same small integer may share
  `runtime.staticuint64s`. The model's `ValueOf` boxes each indirect value in a new variable, so
  two such `Value`s are never `==`. The documentation of `Value` says that `==` does not compare
  the underlying values. Direct pointers, channels and unsafe.Pointers compare as in gc.
- **`==` on `Value`s that hold a func or a map directly panics (incomplete, sound).** A direct
  `Value` holds its data itself in the field `ptr` (an `any`), where gc holds the data word. For
  a func or a map (or a one-element array or struct of one), `ptr`'s dynamic type is not
  comparable, so `ValueOf(f) == ValueOf(f)`, or such a `Value` as a map key, is the run-time
  panic of comparing an uncomparable interface (stuck), where gc compares the words.

## Floats

- **Fused multiply-add (unsound).** The Go spec ("Floating-point operators") lets an
  implementation fuse float operations, computing `x*y + z` with one rounding instead of
  two, and gc does on arm64 (and other targets with an FMA instruction). The model rounds
  every operation (`Float64Semantics`, `Golang/Defn/Predeclared.lean`), so a proof about
  such an expression covers the unfused result only.

  ```go
  x, y, z := 1.0+0x1p-52, 1.0-0x1p-52, -1.0
  r := x*y + z // amd64: 0; arm64 (fused): -0x1p-104
  ```

  An explicit conversion (`float64(x*y) + z`) prevents the fusion in Go; the model cannot
  tell the two apart.
- **`min`/`max` on floats get NaN and negative zero wrong (unsound; issue pending).** Go's
  spec ("Min and max") makes the result NaN if any argument is NaN, and `-0.0` smaller than
  `0.0`. The model's `min.impl t 2` is `if x < y then x else y` and `max.impl t 2` is
  `if x > y then x else y` (`Golang/Defn/Predeclared.lean:38-46`), at every type, and float
  `<`/`>` are false on NaN and on `±0` (`lt_float64`, `gt_float64`, lines 1061-1065):

  ```go
  nan, negz := math.NaN(), math.Copysign(0, -1)
  min(nan, 1.0)  // Go: NaN; model: 1
  max(nan, 1.0)  // Go: NaN; model: 1
  min(negz, 0.0) // Go: -0;  model: 0
  max(0.0, negz) // Go: 0;   model: -0
  ```

  (the other argument orders agree). No translated code or proof uses `min`/`max` at a float
  type today.
- **Explicit conversion of a constant to a type parameter (differs from gc).** gc's explicit
  conversion `T(c)` of a constant `c` to a type parameter `T` converts `c` at its default
  type: an untyped float constant is rounded to `float64` first (as go/types records it). The
  model follows our reading of the spec's Conversions section ("converting a constant to a
  type parameter yields a non-constant value of that type, with the value represented as a
  value of the type argument"): the exact constant is rounded once to the instantiated type
  (goose emits `Convert go.untypedFloat T` of the exact value, `convert_untyped_float32`; an
  integer constant goes through its default type `int`, which is exact).
  Whether gc's behaviour is intended is unresolved. The implicit form (`return c`, `var x T
  = c`) rounds once in gc too.

  ```go
  const H = 1 + 0x1p-24 + 0x1p-60
  func f[T ~float32]() T { return T(H) } // gc (go1.26.0): 0x3f800000; model: 0x3f800001
  func g[T ~float32]() T { return T(-1e-50) } // gc: -0; model: +0
  func h[T ~int64]() T { return T(1e18 + 1) } // gc: 1000000000000000000; model: 1000000000000000001
  ```

## time

- **GODEBUG changed while the program runs (sound only while setenv of `GODEBUG` is stuck).**
  The Go model of the timers (`goose/model/overlay/time/sleep.go`, `makeTimerChan`) fixes a
  timer channel's kind, synchronous (capacity 0) or asynchronous (capacity 1), when it is
  made. gc's runtime instead re-reads `GODEBUG=asynctimerchan` on every `cap`, `len` and
  send of a timer channel, so a program that changes the setting mid-run sees one timer's
  `cap(t.C)` change from 0 to 1, which no model channel does. Witness (go1.26.11 prints
  `0 0 1 1 1` and panics):
  ```go
  t := time.NewTimer(time.Hour)
  c0 := cap(t.C)
  os.Setenv("GODEBUG", "asynctimerchan=1")
  if c0 != cap(t.C) { panic("cap of a timer channel changed") }
  ```
  The model cannot reach this: `os.Setenv`/`syscall.Setenv` have no body (stuck), and the
  runtime-provided setenv hook is to be stuck on the key `GODEBUG` (as
  `TrustedCode/crypto/fips140.lean` fixes its own GODEBUG setting for the run). A model of
  `Setenv` that lets `GODEBUG` change would make this entry unsound.

## log

- **`log.Printf`, `log.Print` and `log.Println` do nothing, and `log.Fatal`, `log.Fatalf` and
  `log.Fatalln` only exit: they read no operand and run no method of one (unsound, accepted).**
  Go's `log.Printf(format, v...)` formats its operands with
  `fmt.Appendf` before writing the line (`log/log.go`), and `fmt` reads each operand, through
  pointers and into struct fields and slice elements at the verbs' depth, and calls an
  operand's `Error`, `String`, `Format` or `GoString` method when it has one; the `Fatal`
  functions do the same (`fmt.Append`, `Appendf`, `Appendln`) before `os.Exit(1)`. The models
  (`TrustedCode/log.lean`, `Printf.impl`, `Print.impl`, `Println.impl`) are
  `λ: "format" "vs", #()` and `λ: "vs", #()` (the last two), and those of the `Fatal` functions
  (Go models, `goose/model/overlay/log`) are `gomodel.Exit(1)`, so a proof over them needs no ownership of the printed values and never runs
  those methods. A data race between a print and a write to a printed value, or a `String`
  method that blocks or has an effect, can verify while Go races, blocks or does the effect:
  ```go
  type T struct{}
  func (T) String() string { select {} }
  func main() { log.Printf("%v", T{}); println("done") } // Go: never prints (fatal error: all goroutines are asleep - deadlock!, tested go1.27.3); the model: prints "done"
  ```
  So can a program that **crashes** in Go. `fmt` recovers a panic of an operand's `String` or
  `Error` and prints it as `%!v(PANIC=String method: ...)`, but if printing the panic's value
  panics too, `fmt` panics with that value (`catchPanic`, `fmt/print.go`). A caller can recover
  that panic; if none does, the program dies:
  ```go
  type T struct{}
  func (T) String() string { panic(T{}) }
  func main() { log.Println(T{}); println("done") } // Go: fatal error: panic while printing panic value: type main.T (exit status 2); the model: prints "done"
  ```
  The same with `log.Print`, `log.Printf` and the `Fatal` functions (where Go dies of the panic
  instead of exiting with status 1; `Fatalln` tested on go1.26.11), and with an `Error` method (`Println` and `Printf`
  tested on go1.26.11 and go1.27.3). (Not so for `fmt` itself: its model printer, of `Fprintf`
  and `Errorf`, is stuck when an operand's method panics, `TestMethodPanicNested` in
  `goose/model/fmt`, and `Sprintf` is Go's own printer, translated, `catchPanic` included.)
  Tolerated as a known limitation (2026-11-30): proofs about printing and logging are low
  priority. A proof does rely on it: etcd-grove's dsverify craq challenge run `craq-s5-2`
  proves `craq_remote_robust` through these models (etcd-grove issues 71 and 56). Proofs that
  need the real behaviour state it as a trust-boundary spec that takes the operands'
  ownership (etcd-grove's craq kit: `notes/axiom-review/dsv-fix6/log-logger-5.md`).

## Grove (`grove_ffi`)

- **The process is assumed not to run out of file descriptors or similar resources
  (environment assumption).** The API has no `Close`: a `Listener` and a `Connection` hold
  their descriptor until the connection fails, and `FileWrite` never closes its temporary
  file (`ioutil.TempFile`; the `*os.File` is closed only by its finalizer, when the garbage
  collector finds it). At the descriptor limit (`EMFILE`), Go's `FileRead` returns an empty
  slice, `FileAppend`, `Listen` and `Accept` panic, and `FileWrite` exits the process
  (`log.Fatal`). The model has no such failure (`IsGroveStep` "FileRead", "FileAppend",
  "Listen", "Accept", "FileWrite", `Ext/Grove/Impl.lean`): it assumes they do not happen.

  ```go
  for {
  	grove_ffi.FileWrite("f", []byte("x")) // leaks a descriptor per call
  	_ = grove_ffi.FileRead("f")            // Go: []byte{} once the limit is reached; the model: "x"
  }
  ```

- **Reading an existing file in `durable/` is assumed to hit no I/O error (environment
  assumption).** Go's `grove_ffi.FileRead` (`goose/testdata/gokv/grove_ffi`) returns an
  empty slice when `os.ReadFile` fails, for an existing file (`EIO`, `EACCES` after a
  permission change, `EMFILE`, above) as for a missing one. The model returns an existing
  file's contents (`IsGroveStep` "FileRead", `Ext/Grove/Impl.lean`; `FileRead.impl`,
  `TrustedCode/github_com/mit_pdos/gokv/grove_ffi.lean`): it assumes reading it hits no
  I/O error. (A missing file reads as an empty slice in both.)

  ```go
  // "f" exists, but reading durable/f fails (EIO, or a permission change)
  d := grove_ffi.FileRead("f") // Go: []byte{}; the model: the file's contents
  ```

- **A node's `durable/` and `tmp/` directories are assumed private, writable, unaliased and
  on one filesystem, and `durable/` to hold exactly the node's initial files when it starts
  (environment assumption).** `FileWrite` creates its temporary file in `tmp/` (in the working
  directory) and renames it into `durable/`; Go's `FileWrite` exits the process (`log.Fatal`)
  when `tmp/` is not a writable directory, is full, or is on another filesystem than `durable/`
  (`rename(2)` fails with `EXDEV`), where the model's returns. A file in
  `durable/` that is missing from the initial `groveNodeFiles` reads as its contents in Go but
  as empty in the model (`FileRead` of a missing name), so the initial state must list every
  file there. The model keeps each valid file name's contents independently
  (`groveNodeFiles`, `Ext/Grove/Impl.lean`). Go's files are `durable/<name>` in the working
  directory, so names alias when `durable/` holds symbolic or hard links, is on a
  case-insensitive filesystem, or is shared with another process or another node started in
  the same directory; and `FileAppend` panics (recoverably) when the file or filesystem is
  read-only. The model assumes none of this happens. Rarely (two concurrent `FileWrite`s of
  one name drawing the same random temporary name, probability about 2^-64), Go's
  `FileWrite` can also rename another call's half-written temporary file; the model writes
  atomically.

  ```go
  // durable/s is a symbolic link to durable/a
  grove_ffi.FileAppend("s", []byte("2")) // Go: FileRead("a") changes too; the model: only "s"
  ```

- **`FileAppend` is assumed to write all of its data (environment assumption).** Go's
  `grove_ffi.FileAppend` ignores the result of `f.Write(data)`: on a full disk (`ENOSPC`)
  the write may stop part-way, and the file then ends with a prefix of `data` (the `Sync`
  that follows may still succeed). The model appends all of `data`, in pieces
  (`FileAppend.impl`, `TrustedCode/github_com/mit_pdos/gokv/grove_ffi.lean`; `IsGroveStep`
  "FileAppend", `Ext/Grove/Impl.lean`).

  ```go
  grove_ffi.FileAppend("log", rec) // disk full: Go: "log" may end with rec[:k];
  d := grove_ffi.FileRead("log")   // the model: d ends with rec
  ```

- **`Listen` and `Accept` are assumed to succeed on a free endpoint outside the ephemeral
  port range (environment assumption).** `Listen` is stuck on an endpoint it does not
  accept (`ListenEndpoint`: not `ValidEndpoint`, that is bits 48-63 set, which
  `AddressToStr` ignores, IP `0.0.0.0` or port 0; or a port below 1024, which needs
  privilege to bind on Linux's default `net.ipv4.ip_unprivileged_port_start`; the model also
  assumes that sysctl is at least 1024), on one the program already listens on, and on the local endpoint of
  a connection (`Connect` picks a local endpoint that is not a key of `groveListen`,
  `IsFreshChan`; `Listen` is stuck on an endpoint that is not a key) (`IsGroveStep`
  "Listen", `Ext/Grove/Impl.lean`). Otherwise Go's `grove_ffi.Listen` panics when
  `net.Listen` fails, and `Accept` when `Accept` fails: the model assumes the endpoint is
  not used by another process, its port is outside the ephemeral port range from which the
  OS picks the local endpoints of outgoing connections (Linux:
  `/proc/sys/net/ipv4/ip_local_port_range`, 32768-60999 by default), its IP is an address
  of the node (otherwise `net.Listen` fails with `EADDRNOTAVAIL`), and no resource limit is
  hit (above), so a Go run in which they panic, possibly recovered by the program, is not a
  run of the model. (The model's `Connect` never picks an endpoint the program may listen
  on, a key of `groveListen`; Go's OS may pick one whose port is ephemeral, and the
  program's later `Listen` of it panics.)

  ```go
  l := grove_ffi.Listen(a) // Go: panics if another process listens on a, or a's IP
                           // is not the node's; the model: a listener
  c := grove_ffi.Connect(srv) // Go: the OS picks the local endpoint, e.g. 127.0.0.1:48688
  m := grove_ffi.Listen(b)    // b = 127.0.0.1:48688: Go: panics (bind: address already
                              // in use); the model: c's local endpoint is not b
  ```

- **The network is closed: only Grove nodes send to Grove endpoints (environment
  assumption).** The model's `Receive` returns only a message some `Send` sent to the
  endpoint (`IsGroveStep` "Receive", `Ext/Grove/Impl.lean`). Over TCP, any peer can connect
  to a listener and send arbitrary bytes; `grove_ffi.Receive` reads an 8-byte length header
  and then `make([]byte, dataLen)`, which panics for a header of `2^63` or more.

  ```go
  // a foreign peer connects to a Grove listener and sends 8 bytes 0xff...
  r := grove_ffi.Receive(c) // Go: panics (makeslice: len out of range); the model: a sent message
  ```

- **`GetTimeRange` assumes the wall clock stays within 10ms below one global time that never
  decreases (environment assumption).** Go's `grove_ffi.GetTimeRange` returns
  `(now, now+10ms)` for the node's wall clock `now` (`time.Now().UnixNano()`). The model
  returns a range that contains a global time which never decreases, across all nodes
  (`IsGroveStep` "GetTimeRange", `Ext/Grove/Impl.lean`): it assumes every node's clock reads
  a value in `[t-10ms, t]` of that time `t`. A clock step (NTP, `settimeofday`) back by more
  than 10ms, or a skew of more than 10ms between nodes, breaks it. It also assumes the clock
  reads, as `uint64` nanoseconds, below `2^64 - 10ms` (Go's `t + 10e6` then does not wrap):
  a clock in the 10ms before 1970-01-01 (`UnixNano` negative) makes Go return `h < l`, where
  the model's range has `l <= h`.

  ```go
  l1, _ := grove_ffi.GetTimeRange()
  // the clock is stepped back by 1s, or l1 is sent to a node whose clock is 1s behind
  _, h2 := grove_ffi.GetTimeRange()
  if h2 < l1 { panic("time went backwards") } // Go: panics; the model: l1 <= h2
  ```

- **`GetTSC` assumes the TSC is monotone across the cores the goroutine runs on
  (environment assumption).** Go's `grove_ffi.GetTSC` is a bare `RDTSC` on amd64
  (`CNTVCT_EL0` on arm64), with no serializing instruction and no pinning to a core. The
  model's TSC never decreases on a node (`IsGroveStep` "GetTSC", `Ext/Grove/Impl.lean`):
  it assumes the counters of the node's cores are synchronized, so that a read after a
  goroutine moves to another core, or one the CPU executes early, is not smaller.

  ```go
  a := grove_ffi.GetTSC()
  runtime.Gosched() // the goroutine may resume on another core
  b := grove_ffi.GetTSC()
  if b < a { panic("tsc went backwards") } // Go: panics on unsynchronized TSCs; the model: a <= b
  ```

- **A crash leaves a Grove node's state arbitrary; files are not durable.** The extension's
  crash relation is `True` (`ExtSemantics.crash`, `Ext/Grove/Impl.lean`): after a crash a
  node's files and TSC may be anything, so nothing a node wrote is known to survive. There
  is no crash adequacy theorem for Grove: `grove_single_node_adequacy`
  (`Ext/Grove/Adequacy.lean`) is fail-stop, and a verified Grove program is verified only
  for executions without crashes.

## The environment at launch

- **A removed GODEBUG setting with its old value stops the program before it starts
  (unsound, an unmodelled launch condition).** gc's runtime refuses to run a program whose
  `GODEBUG` environment variable gives a removed setting the value that selected the old
  behaviour. Go 1.27.3's removed settings and their old values are `x509sha1=1`,
  `tlskyber=0`, `gotypesalias=0`, `tlsunsafeekm=1`, `tlsrsakex=1`, `tls3des=1`,
  `tls10server=1`, `x509keypairleaf=0` and `asynctimerchan=1` or `2`
  (`internal/godebugs.Removed`, [`src/internal/godebugs/table.go:102-112`](https://github.com/golang/go/blob/go1.27.3/src/internal/godebugs/table.go#L102-L112));
  another value of a removed setting is accepted. At startup `parsegodebug`
  ([`src/runtime/runtime1.go:521-534`](https://github.com/golang/go/blob/go1.27.3/src/runtime/runtime1.go#L521-L534),
  called from `schedinit` through `parseRuntimeDebugVars`) records the first such setting, and
  `runtime.main`
  ([`src/runtime/proc.go:220-225`](https://github.com/golang/go/blob/go1.27.3/src/runtime/proc.go#L220-L225))
  ends the process with a fatal error after the runtime's own initializers and before any
  other package's (`proc.go:269`) or `main.main`. The same setting in `go.mod`'s `godebug`
  lines is refused by `cmd/go` at build time, so only the environment reaches this. Witness
  (go1.27.3, linux/amd64):
  ```go
  var x = initX()
  func initX() int { fmt.Println("package initializer ran"); return 1 }
  func main() { fmt.Println("main ran", x) }
  ```
  ```
  $ GODEBUG=x509sha1=1 ./prog
  fatal error: removed GODEBUG "x509sha1" set to old value "1" in environment (https://go.dev/doc/godebug#go-124)

  goroutine 1 [running, locked to thread]:
  runtime.fatal(...)
  	.../src/runtime/panic.go:1267 +0x74
  runtime.main()
  	.../src/runtime/proc.go:224 +0x2aa
  $ echo $?
  2
  ```
  (`GODEBUG=x509sha1=0` prints both lines.) The model has no process environment and no such
  outcome: a program starts with its package initializers. So every adequacy and robustness
  result holds only for processes launched without such a setting in `GODEBUG`; launched
  with one, a program verified not to panic still ends with this fatal error. Like the
  `fips140` setting (`TrustedCode/crypto/fips140.lean`, `godebugFips140`; `README.md`,
  "Environment premise (GODEBUG `fips140`)"), it is a fact about the launch environment, not
  about the program; unlike it, it is not a premise any theorem names. No proof is known to depend on it.
  Found by an axiom review of etcd-grove (its issue 76).

## Program exit

Not unsound (the model has more executions than Go), but easy to misread. `syscall.Exit`, and
so `os.Exit` and every logger's `Fatal` that calls it, is modelled as `AngelicExit`
(`TrustedCode/syscall.lean`; the instruction in `GooseLang/Lang.lean`), which steps to itself
forever:

- **The other goroutines keep running.** In Go the process ends at the exit; in the model only
  the exiting goroutine stops, and the program's other goroutines (and other machines) go on. A
  Go run up to the exit is a prefix of a model run, so the adequacy theorems cover it, and a
  proof must also show the goroutines that run on in the model safe.
- **Any exit status is a safe end.** An exiting goroutine is neither stuck nor panicking, whatever
  its `code`, so `os.Exit(1)` (or `log.Fatal`) on a failed check is a run the adequacy theorems
  count as safe, exactly as `os.Exit(0)` is. A program meant to check a property (a
  linearizability checker run beside a system, an assertion) must report a violation by
  panicking: one that exits on a violation is verified to do nothing about it. In a deployment of
  several machines, Go's run of a machine that exits is the model's run in which the scheduler
  stops picking that machine after the exit.

Witness: `goose/model/runtime/exit_test.go` (`TestExitEndsProgram`: after `os.Exit(3)` neither
the deferred function nor the other goroutine runs, status 3). `README.md`, "Program exit", says
the same.

The Go model of `crypto/internal/sysrand.Read` (`goose/model/overlay/crypto/internal/sysrand`)
ends the process the same way where Go's `Read` ends it with a fatal error
(the runtime's `fatal`: status 2, no deferred function, no `recover`;
`goose/model/cryptorand/cryptorand_test.go`, `TestFatalEndsProgram`): a failed read of the kernel's
random source is a run the theorems count as safe. (The model calls `internal/gomodel.Exit(2)`,
whose model is `syscall.Exit`'s, `AngelicExit`, so that the overlay imports no `syscall` and a
program may translate a `syscall` of its own beside `crypto/rand`.) Other calls of the runtime's
`fatal` (`crypto/rand.fatal`, `crypto/internal/fips140.fatal`) have no model: a call is stuck.

## crypto/rand

- **The bytes are arbitrary.** The model of the kernel's random source (`sysrand.Read`) writes
  an arbitrary byte to each element: their distribution, and the uniqueness of what is drawn
  from them (a UUID, a key), are not modelled, so no theorem says anything about them.
- **Only the default reader is specified.** `crypto/rand.Read` is translated with both of Go's
  branches, but its spec (and `crypto/internal/rand.defaultReader_readerOk`) holds only while
  `Reader` holds the package's own reader (`crypto.rand.isInitialized`); a program that assigns
  `crypto/rand.Reader` is outside the specs (Go's `Read` then ends the process on the replaced
  reader's error, a call of the unmodelled `fatal`, stuck).
- **FIPS 140-3 mode is stuck, not a panic, through `crypto/rand`.** `crypto/internal/fips140/check`'s
  `init`, which with `purego` panics in FIPS 140-3 mode, is not run by the model; a package that
  imports `crypto/rand` is initialized after `crypto/rand`, so the model is stuck in `drbg`'s `init`
  (the Go model of `fips140.CAST`) before it. The specs take
  `godebugFips140 = "" ∨ godebugFips140 = "off"` as a hypothesis.
- **FIPS 140-3 mode through `crypto/fips140` (unsound, open).** `crypto/fips140`'s config cuts all
  its imports (`Perennial/Code/crypto/fips140.toml`), so neither `crypto/internal/fips140`'s nor
  `check`'s `init` runs when a package reaches them only through `crypto/fips140` (or `crypto/sha1`,
  `crypto/sha256`, ... , which import it). Go initializes `check` before any such package's `init`
  and panics there with `fips140=on`, `only` or `debug` (and in `crypto/internal/fips140`'s `init` for
  an unknown value); the model goes on. Witness (`-tags purego`, `GODEBUG=fips140=on`: Go panics,
  the model reaches the exit, a safe end):
  ```go
  // package p
  import ("crypto/fips140"; "os")
  var _ = fips140.Enforced
  func init() { os.Exit(0) }
  // package main: import (_ "a/p"; "crypto/rand"); func main() { ... }
  ```
  (With `p` importing only `os`, Go initializes `p` before `check` and exits too: no divergence.)
  A theorem about such a program holds only for runs with the setting unset or `off`, but does not
  say so unless its proof needed the condition. The fix is for `crypto/fips140` to import
  `crypto/internal/fips140` (and its initialization specs to take the condition). Found by the
  adversarial review of the `crypto/rand` change (2026-12-01).
- **Not modelled:** the one-minute timer of `sysrand.Read` and its message on standard error, and
  BoringCrypto builds (`README.md`, "Platform").

## The step bound of the adequacy theorems

Not unsound, but hard to read. Every adequacy theorem (`goose_adequacy`,
`goose_crash_adequacy`, `goose_dist_adequacy`, `goose_dist_crash_adequacy`) is about
executions of fewer than `N` steps, for the time-receipt bound `N` (`receiptBound GF`,
`README.md`, "Bounded layer, time receipts and thread tokens"). For a distributed
system, `N` bounds the *aggregate* number of steps: the interleaved steps of all nodes
together, crashes included (`DistNsteps`, `DistCrashNsteps`, `DistLang.lean`), since the
step fuel and the receipts are global.

As long as a proof does not need the bound to be small, this costs nothing: the client
takes `N = n + 1`, and the top-level theorem mentions no bound (`netfs_crash_safety`).
Once a proof needs `receiptBound GF ≤ B` (a counter that receipts keep below `2^64`,
`wp_clock_incr`), the client's theorem holds only for executions of fewer than `B`
steps in total over all nodes. That is an assumption about a count of parallel steps,
which is hard to relate to anything a reader knows about a running system. An
assumption about real time would be cleaner: each node takes at most so many steps per
unit of time, and the system runs for so long. A per-node step bound (receipts in the
local ghost state, raised in the review of PR #636) would be a step towards that, but is
not what the theorems say today.
