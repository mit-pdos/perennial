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
- `etc/goose-lean-check.py` (now `etc/goose-lean-equiv.py`): exports packages, runs Lean goose, and generates
  `Perennial/Goose/Tests/<pkg>.lean` (now `Equiv`), one theorem per function Lean goose
  translates: the denotation of its output is the `.impl` the Go translator
  generated, by `kernel_rfl`. It lists each function not translated and why.
  So far: `goose/testdata/examples/unittest`, 90 functions translated and checked
  (of 369 declarations); `goose/testdata/examples/semantics`, 130 (of 567).

## Current setup: both translators, with proofs of equivalence

Both translators are kept. The Go translator still writes `Perennial/Code`, which
the proofs use. `etc/update-goose-new.py` also exports every package it translates
with goose-ast to `Perennial/GoSource` (only the functions the package's goose
config translates; the others by name), and then runs `etc/goose-lean-equiv.py`.
That script runs Lean goose on every export and writes
`Perennial/Goose/Equiv/<pkg>.lean`, with one theorem per function both translators
translate:

    theorem goose_F : ∀ (T0 ... : go.GoType),
      Out.implOf (translateFunc src "F") [T0, ...] = .ok (F.impl T0 ...)

The kernel checks it (`kernel_rfl`). The module also lists, in a comment, the
Go translator's functions that Lean goose does not translate yet, with the reason.
`Perennial/Goose/Equiv.lean` imports them all. They lie outside `Perennial.lean`'s
closure, and `etc/lean-ci.sh` builds them in its `other` group.

Every function and method the Go translator translates is proved equal: the
1,891 `.impl`s of the 72 packages whose Code files have any, including `init`
functions and the `F'deferred` variants of functions that call `recover()`. On
etcd-grove's translations (outside this repository), 18,100 of its 18,103
functions and methods are proved equal. The other three are two functions that
use a constant the project's goose config axiomatizes: the Go translator refers
to the constant's (opaque) definition by name, and Lean goose inlines its value.

The equality is of denotations (`val`s), so it holds through spellings that unfold
to the same term (`go.byte` for `go.uint8`). `etc/goose-lean-diff.py` measures the
stronger, textual equality of the declarations Lean goose would derive
(`Perennial/Goose/Emit.lean`), the requirement for a later switch.

The prototype of deriving a Code file from the translation (`goose_derive`,
`Perennial/Goose/Derive.lean`, `etc/goose-lean-code.py`) is kept for that switch.
Tried on crashfs, it reproduced the Go translator's declarations exactly, and the
package's proofs built unchanged. No Code file uses it now.

Sources: the standard library comes from go1.26.11. The external projects'
checked-in translations come from goose-lang/std and goose-lang/primitive at
their `upamanyus-fixes` branches (2026-02-17) and tchajed/marshal at its pull
request #7 (2026-02-11). With those, today's Go translator reproduces the
checked-in Code files except that the std and marshal files predate the
`«T#tp»` binder names (#724, #726), and one `syscall` docstring line number
differs.

## Switching to Lean goose (later)

The requirement: Lean goose translates every package the Go translator
translates today (the lists of `etc/update-goose-new.py`), and every existing
proof stays proven.

**The acceptance test is textual identity.** For each package, the declarations
`goose_derive` elaborates must be the Go translator's, token for token (whitespace
and the `go: file:line` docstrings aside, or those too). Then no proof can tell the
difference, whatever tactics it uses, so the full build (`lake build Perennial`,
`GeneratedProof`, `Proof`) passing is a confirmation, not the test. crashfs meets
it today. The harness to build first: `etc/goose-lean-diff.py`, which runs both
translators on every package of `update-goose-new.py` and on the 24 goose gold
files, and reports each differing declaration; the switch happens when it reports
none. Where Lean goose must copy a known Go translator bug to be identical
(#739), the fix lands in both, through `/fix-semantics`.

**Where things stand (2026-12-13, branch `verigoose-etcdgrove/2026-12-13`):** Lean
goose writes whole files. `translateFile` (`Perennial/Goose/TranslateFile.lean`)
produces every declaration of the Go translator's file, in its order: type
descriptors, field lists and underlying types, structures and the other Lean
types of values, each type's `TypeAssumptions` class (method sets and
`MethodUnfold`s included), unnamed struct types, constants, package variables,
`opaque` declarations of trusted and axiomatized code, `skipped'`, function names
and `.impl`s, `info'`, `initialize'` and the `Assumptions` class; `Package.files`
(`Perennial/Goose/File.lean`) prints them as `File.Write` does, with the chunks of
`leanChunks`. `etc/goose-lean-diff.py` compares the files byte for byte: 90 of
Perennial's 94 packages are identical, and the other four differ only where their
checked-in files are stale (`std` and `marshal` predate the `«T#tp»` binders, one
`syscall` docstring line). The goose config is an input: Lean goose interprets it
(`Filter.lean`); the exporter copies it, with what `util.ExtendFilter` adds.

On etcd-grove (its `etc/goose.py --export-ast`, branch `goose-lean-export/2026-12-13`,
which runs goose-ast with each project's flags, overlays, model overlays, build tags,
`-lean-root` mappings and configs), all 651 packages of its 86 projects, in all of its
module roots, are byte-identical to the checked-in files (for rabia and quepaxa, after the
post-processing `etc/goose.py` applies to any translator's output, `expand_comment_tabs`).

`goose-lean [-out DIR] [-check] [-j N] EXPORT.lean...` (`lake build goose-lean`;
`Perennial/Goose/Main.lean`) is Lean goose as a command: it reads each export as data
(`ReadSource.lean` parses the export's text; nothing is elaborated), translates the packages
in parallel, and writes, or with `-check` compares, the files where goose writes them. The
pipelines take it with `--translator lean` (Lean goose writes `Code`; proofgen and
everything else as before) or `--translator both` (goose writes `Code`, Lean goose checks
it is the same): `etc/update-goose-new.py` here, `etc/goose.py` in etcd-grove. The default
is still the Go translator. Measured on 16 cores: Perennial's packages, `both` 17 s, `lean`
14 s; etcd-grove's `etc/goose.py --check`, Go 90 s, `lean` 110 s, `both` 153 s.

The `Assumptions` classes come from the same data as the Go translator's: the
package class's fields are each defined type's `T_instance : T.TypeAssumptions`,
each unnamed struct type's, each function's `F_unfold : FuncUnfold F [..] F.impl`
(not the axiomatized ones), and each import's `Assumptions`; a type's class is
written from its definition and from the method sets of `T` and `*T`, which
go/types computes and the exporter copies (`Go.TypeSpec.methodSet`). Like the Go
translator, Lean goose writes these classes as text (`TypeAssumptions` fields are
Lean propositions, not GooseLang); what they claim about the runtime's functions
is `Out.Package.FuncsUnfold`.

**The work, by component:**

1. *Exporter* (`goose/goast`, Go). Export everything the translator reads:
   all declarations (types, methods, constants, package variables, `init`), all
   expressions and statements, selections (field index paths, method values,
   promoted methods), method sets, `InitOrder`, instantiations, exact constant
   values (floats, complex) and positions. go/types computes these; the export
   records them, so Lean does not reimplement type checking. The package's goose
   config is exported as decisions per declaration (translate, trust, axiomatize,
   skip, with reasons), computed by the existing `declfilter`; model overlays
   keep loading through `util.LoadPackages`.
2. *Translator* (Lean). Function and method bodies are ported (`Translate.lean`,
   from `goose.go`); what remains is the declaration level of `types.go`,
   `interface.go`, `anon_structs.go`, `layout.go` and `skip.go`: `Out.Package`
   gains types, globals, the package initialization, and the
   trusted/axiomatized/skipped declarations with their reasons.
3. *Emitter* (`Emit.lean`). Port `lean_types.go` and the declaration printing of
   `glang/lean.go`: type descriptors, structures and field lists,
   `TypeAssumptions` classes, method sets and `MethodUnfold`, `opaque`
   declarations, `skipped'`, globals, the general `initialize'`, anonymous
   structs, import aliases, docstrings.
4. *Pipeline.* `update-goose-new.py` runs goose-ast and `etc/goose-lean-code.py`
   instead of goose, package by package as each one passes the diff (a package
   can switch as soon as all of it translates identically).
5. *What stays in Go.* goose-ast and `util` (loading, overlays), `declfilter`,
   `modelcheck`, `skiplint`, and `proofgen`, which imports the Go translator's
   packages for names and types: it keeps working while the Code files are
   identical, and is ported (deriving `GeneratedProof` from `Out.Package`) only
   after the switch. The Go translator's own code is deleted last.
6. *Trust.* The trusted translator becomes the Lean files under
   `Perennial/Goose` that produce declarations (`GoAst`, `Translate`, `Emit`,
   `Print`, `Naming`, `Derive`) plus the exporter; `etc/trusted-delta.py` and the
   review criteria are updated to say so.

**Build cost.** Deriving semantics' 143 translated functions, with their
per-function theorems, takes 88 s, against 25 s for the whole Go-generated file
(473 `.impl`s): about 0.6 s per function against 0.05 s. The check that Lean goose
computes the value is cheap (5 s for unittest, 13 s for semantics). The
per-function theorem dominates; options: make it cheaper (strings in `Out` as
bytes, so the kernel need not evaluate `String.toUTF8`), check it only in CI, or
trust the printer as the Go translator's printer is trusted today.

**Prerequisites:** the pinned go1.26.11 (the standard library translations come
from its sources, and the comparison must use the same sources), and checkouts of
the four external projects.

## Plan

**Stage 1: parity with the Go translator.** (Function and method bodies: done,
up to equal denotations.) Port the remaining constructs,
measured by `etc/goose-lean-diff.py` over all of `Perennial/Code`; roughly in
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
