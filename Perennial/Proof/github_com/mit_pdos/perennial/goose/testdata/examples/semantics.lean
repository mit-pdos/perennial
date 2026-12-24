/-
The proofs of the goose `semantics` test package: the shared definitions (`Base`) and
the linked results (`Link`), `github_com.mit_pdos.perennial.goose.testdata.examples.semantics.wp_<F>`
for each proved function `F`. By Go source file:

* `arrays.go`: range loops over arrays.
* `builtin.go`: the builtins `min` and `max`.
* `control_flow.go`: `fallthrough`, and `break` in a `switch`.
* `conversions.go`, `int_conversions.go`: conversions (the `[]byte -> string`
  conversion is handled with `wp_bytes_to_string`) and integer conversions.
* `generic_interface.go`: a type-parameter value converted to an interface (an argument,
  an assignment, a result).
* `generic_blank.go`: blank type parameters (`_`): two in one type, in a method's receiver
  and in a generic function, each at its own position, and instantiations that differ only
  in a blank parameter being different types.
* `generic_captured.go`: type parameters named like their type, like its fields, or like a
  framework name (`loc`), whose binders goose decorates (`«loc#tp»`): field reads and writes,
  a method, and instantiations told apart by their argument.
* `generic_renamed.go`: a generic type whose type parameters are named like names goose
  renames (`Val`, `Index`): field reads and writes, methods, and instantiations that differ
  only in the order of their arguments being different types.
* `interface_compare.go`: `==` of interfaces that hold structs, and an `unsafe.Pointer`.
* `interfaces_complex.go`, `type_equality.go`, `structs.go`, `new.go`, `slices.go`.
* `labels.go`: labeled `break` and `continue` (`catchLabel` at the labeled statement): out
  of inner loops and `switch`es (`doPrintf`'s shape), of a labeled `switch`, and of labeled
  range loops; `countPairs` for every `n`.
* `loopvars.go`: each iteration of a loop has its own iteration variables, also when only the
  receive of a `select` clause captures them.
* `nil.go`: comparisons with `nil`.
* `panic.go`: `panic`.
* `precedence.go`: operator precedence.
* `range_string.go`: a range loop over a string (`countRune`, by `wp_string_for_range`).
* `recover.go`: `panic` and `recover`: a panic recovered by a deferred function
  literal that sets a named result (`recoverNamed`), a panic raised two calls down
  inside a loop that reaches a recovering `defer` (`catchTwoDeep`), and a panic that
  runs the deferred functions and continues (`panicUnrecovered`).
* `recover_deferred.go`: `recover()` in a function or method called by `defer`, whose
  `F'deferred` reads the cell that `defer F(...)` passes it (`$recover`) with
  `wp_recoverPanic`, as a deferred literal reads `$panic`: a deferred method and a
  deferred function that recover (`methodRecover`, `topRecover`), a deferred method
  that panics again (`repanic`), one with its own recovering deferred literal, a second
  cell (`twoCells`), one deferred when nothing panics (`recoverNotPanicking`), and a deferred
  literal that defers recovering calls and so reads the outer cell as `$recover`
  (`outerSeenByLiteral`; `defersOnlyRecovering` when it does not recover itself).
* `select_default.go`: a `select` whose `default` is not its last clause: before a send and a
  receive, between two receives, between two sends (evaluated in source order), and inside
  another `select`'s `default`.
* `anon_structs.go`: unnamed struct types (each modeled by a generated structure): field
  reads, writes and addresses, a pointer to one, one type in two functions, one nested in
  another, and one with a type parameter captured by a closure (as `sync.OnceValue`'s).
* `allocator.go`: nothing stated yet (see `Base`).
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Link

@[expose] public section
