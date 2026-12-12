# Goose in Lean

Goal: state, and eventually prove, that a Go program compiled by gc and run on
the Go runtime behaves as Perennial's reasoning about its goose translation
says. This needs goose itself to be a Lean function, so that its behavior can be
stated and reasoned about. This document is the plan; the first stage is
implemented (see "Status").

## The chain of claims

```
Go source ──front end──▶ Go.Package ──translate──▶ Out.Package ──denote──▶ GooseLang vals
 (text)    (go/parser,    (typed AST,   (Lean goose)  (data)       (structural)  + Assumptions
            go/types)     Lean data)                                               │
                              │                                                    │ program logic,
                              │ GoSem (Go spec semantics, Lean)                    │ adequacy
                              ▼                                                    ▼
                         Go behaviors  ⊆ (refinement theorem) ⊆  GooseLang behaviors ⊨ spec
```

The end-to-end statement: for a package `src : Go.Package`,
`translate src = .ok out`, and a Perennial proof about the denotation of `out`,
every behavior of `src` under `GoSem` satisfies the spec. Its trusted parts
would be:

1. **gc and the runtime implement `GoSem`** on linux/amd64. Irreducible: it is the
   claim that the compiler implements the Go spec. It is testable: `GoSem` is to
   be executable (an interpreter on `Go.Package`), so it can be run against
   `go run` on the Go repository's `test/` directory and goose's testdata.
2. **The front end**: `Go.Package` is the parse and type-check of the source.
   Today that is `go/parser` and `go/types` plus the exporter
   (`goose/goast`), which copies their output and makes no translation
   decisions. It can be reduced later (below).

Everything else (`translate`, `denote`, the refinement theorem, the program logic
and adequacy) would be Lean definitions and proofs. Today, by contrast, the
whole Go translator is trusted: it gives Go its semantics.

## Design decisions

**The front end stays in Go for now, and its output is data.** Porting
`go/types` (untyped constants, generics, method sets, embedding) is a large job
with no payoff until the translator is ported. Goose already relies on what
`go/types` records, and the exporter only copies it: each expression's type, mode
(`Addressable`, `IsType`, ...) and constant value, and each identifier's object.
`Go.Package` (`Perennial/Goose/GoAst.lean`) is that information as a Lean
inductive. Types are unaliased; the underlying types of the named types a
package mentions are in its `typeDecls`.

**Goose's output is one Lean value, closed, with a denotation.** `Out.Package`
(`Perennial/Goose/Out.lean`) is GooseLang syntax as plain data:
- Go types may mention the declaration's type parameters by position
  (`tparam i`), so a generic function's body is one value, not a Lean function
  of its type arguments.
- References to framework definitions (`exceptionDo`, `doFor`, ...) are
  constructors (`Out.Prim`), not Lean names.
- Names of other packages' types and functions are their full Go names
  (`"<pkg path>.T"`), not references to Lean declarations of other packages.
  The output of one package depends on nothing generated for another.

`Out.Val.denote tys` (`Perennial/Goose/Denote.lean`) maps it to GooseLang
structurally, making no choices. Being data, the output can be computed,
compared and reasoned about; `Out.Package.FuncsUnfold` is what it claims about
the runtime's functions (today, the `<f>_unfold` fields of each package's
`Assumptions` class).

**Faithful port first.** `Perennial/Goose/Translate.lean` follows
`goose/goose.go` function by function, with the same names, quirks included
(for example the order in which a `var` declaration's specs are nested). The
printer's choices (`goose/glang/lean.go`: how a statement and its continuation
are sequenced, how a `let` of several names destructures a tuple) are helpers
of section "Printer forms". The reason: the port can then be checked against the
Go translator by proof, function by function, on every package Perennial
translates. Cleanups come after parity, each a visible change of the generated
code.

**Everything reduces in the kernel.** The translator uses structural recursion
only (no `partial`, no well-founded recursion), so that "goose outputs X for
package P" is provable by evaluation. Pitfalls found so far, all fixed:
- Lean derives neither `DecidableEq` for nested inductives nor a reducible
  `BEq` (its derived `BEq` is `partial`): type identity `Ty.beq` is written out.
- Lean may choose an encoding of a mutual structural recursion that does not
  reduce: each mutual block has `termination_by structural`.
- `for i in [0:n]` loops and parallel `for x in xs, y in ys` loops do not
  reduce: loops are over lists.
- A `module` sees only exposed definitions of what it imports, and core's
  `Nat.repr` is not exposed: `natStr` replaces `toString` on naturals.
- The elaborator's `whnf` gives up on some of these reductions (a `match` on a
  list inside a structural recursion on a nested inductive) that the kernel
  does: the checks use `kernel_rfl` (`Perennial/Goose/KernelRfl.lean`), which,
  like `decide +kernel`, has only the kernel check `Eq.refl`.

## Status (stage 0, done)

- `Go.Package`, the typed AST: expressions, statements and function
  declarations of the supported subset; the rest is exported as
  `unsupported "<what>"`, so any package exports.
- `goose/cmd/goose-ast` (package `goose/goast`): the exporter, which loads
  packages with goose's loader (`util.LoadPackages`: build tags, overlays, model
  overlays) and writes `Perennial/GoSource/<pkg>.lean`.
- `Out.Package` and its denotation; a printer (`Perennial/Goose/Print.lean`)
  writing it in the Go translator's syntax.
- Lean goose for functions without receivers: parameters and results (named or
  not), local variables (`:=`, `var`), assignment (also of several values and of
  a call's several results), `op=`, `++`/`--`, `if`/`else`, `for` (without
  per-iteration copies of escaping loop variables), `break`/`continue` without
  labels, `return`, calls of package functions (also generic), conversions and
  implicit conversions, unary and binary operators (shifts, `&&`, `||`, `!=`),
  constants of basic types.
- `etc/goose-lean-check.py`: exports packages, runs Lean goose, and generates
  `Perennial/Goose/Tests/<pkg>.lean`, one theorem per function Lean goose
  translates: the denotation of its output is the `.impl` the Go translator
  generated, by `kernel_rfl`. It lists each function not translated and why.
  So far: `goose/testdata/examples/unittest`, 90 functions translated and checked
  (of 369 declarations); `goose/testdata/examples/semantics`, 130 (of 567).

## Status (stage 2 prototype: Code files from the data value)

One package, `goose/testdata/examples/crashfs`, has its `Perennial/Code` file
generated from Lean goose's translation instead of by the Go translator
(`etc/goose-lean-code.py`). The file holds:

- `translation : Goose.Out.Package`, the translation as an explicit value
  (`Perennial/Goose/Source.lean` prints it);
- `translation_eq : translatePackage <exported source> = .ok translation`, by
  `kernel_rfl`, so the value is what Lean goose computes from the Go source;
- `goose_derive translation` (`Perennial/Goose/Derive.lean`), which evaluates the
  value and elaborates the declarations the Go translator writes
  (`Perennial/Goose/Emit.lean`): `pkg_id`, each function's name and `.impl`
  (printed by `Print.lean`, with the Go translator's names: `Naming.lean` ports
  `ToIdent`/`LeanQuote` and goose's keyword lists), `PkgInfo`, `initialize'`,
  the `Assumptions` class. Each is followed by a theorem tying it to the value:
  `F = goStr (translation.path ++ ".F")`,
  `translation.implOf "F" tys = some F.impl`,
  `initialize' = initPackage pkg_id.<pkg> [<imports' initialize'>]`, and
  `Assumptions.of_translation : translation.FuncsUnfold → <imports' Assumptions> →
  Assumptions`: the package's assumptions about the runtime follow from the
  meaning of the translation.

The derived declarations are textually the Go translator's (whitespace aside),
and every proof about the package builds unchanged, through the end-to-end
`crash_safety` (no `sorryAx`). The Go source of a converted package must be fully
translated by Lean goose; for that, Lean goose gained package-qualified function
and constant references, the predeclared functions (`panic`, `len`, ...), and
`Out.GoType.alias`, which keeps goose's spelling of abbreviations
(`go.untypedBool` for `go.bool`) while denoting the type itself.

What a converted package still lacks, in the order other packages need it: type
declarations (`T.ty`, structures, `TypeAssumptions`), methods, package
variables and `init` functions, the goose config (`declfilter`) as an input, and
the docstrings (`go: file:line:col`) of the Go translator.

## Plan

**Stage 1: parity with the Go translator.** Port the remaining constructs,
measured by `etc/goose-lean-check.py` over all of `Perennial/Code`; roughly in
order of use: selectors (fields, methods, package-qualified names), composite
literals, indexing and slicing, builtins (`len`, `append`, `make`, `new`, ...),
constants and package variables, type declarations, methods and method sets,
interfaces, function literals, `defer`/`recover`, `switch` and type switches,
`select` and channels, `range`, labels, per-iteration loop variables, package
initialization, anonymous structs. Also the inputs that are not Go: the
package's goose config (`declfilter`: translate/trust/axiomatize/skip) becomes
part of the input. Then everything else the generated file contains (type
descriptors, field lists, method sets, global variables, `initialize'`,
`PkgInfo`) becomes fields of `Out.Package`.

**Stage 2: generate Perennial/Code from Lean goose.** Each generated package
file holds (or imports) its `Go.Package`, the translation printed as an explicit
`Out.Package` value, and the theorem that `translate` computes it
(`kernel_rfl`; per function if one equation for a large package is too slow).
The names proofs use (`f.impl`, `T.ty`, the `Assumptions` class) are kept,
defined from that value, so existing proofs are unaffected; the `Assumptions`
class's semantic fields become `Out.Package` predicates (`FuncsUnfold`, ...),
and proof scaffolding (Lean structures for struct values, field get/set
lemmas: proofgen's output) is stated in terms of it. The Go translator is then
retired: goose is the exporter plus Lean goose.

**Stage 3: reduce trust in the front end.** Options, cheapest first: check the
export (print `Go.Package` back as Go source and compare with the `gofmt`ed
input; re-check the recorded types with a Lean type checker, which checks
rather than infers); then port the parser, so the input is the source text.

**Stage 4: the Go semantics and the refinement theorem.** `GoSem`, an
operational semantics of `Go.Package` following the Go spec, executable for
differential testing against gc. Then the theorem that a translation refines
it: if `translate src = .ok out`, every behavior of `src` is a behavior of the
denotation of `out`, given the model's assumptions (a GooseLang execution that
gets stuck, such as one hitting an `AngelicExit` or a modelled limitation, is
excluded by the safety the program logic proves: the model may be less defined
than Go, never more). Proved by simulation, construct by construct, which the
structure of the translator (one function per construct) is meant to support.

**Stage 5: the end-to-end theorem**, combining stage 4 with Perennial's
adequacy theorems.

## Open questions

- Stage 2 changes what `Perennial/Code` files contain (a data value plus
  definitions derived from it). The prototype checks in the `Go.Package` export
  (`Perennial/GoSource`) and proves `translation_eq` in the Code file, so a
  Code file depends on the translator; the alternative keeps the export and the
  check out of the build, with the value alone as the source of truth.
- The goal is theorems about the Go compiler's *implementation*. That needs, at
  the other end of the chain, a semantics of what gc produces (or a verified
  model of gc's passes) rather than only the Go spec; stage 4's `GoSem` would
  then be the middle of the chain, related to gc's IR by a proof or by
  differential testing.
