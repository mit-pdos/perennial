# Perennial Proof Reference (Lean)

Detailed reference for the GooseLang/Go proof tactics, the
Perennial-specific proof mode helpers, and the main specification lemmas. For a
guided introduction see [`PERENNIAL_PROOF_TUTORIAL.md`](PERENNIAL_PROOF_TUTORIAL.md);
for the generic Iris proof mode see [`IRIS_PROOF_MODE.md`](IRIS_PROOF_MODE.md).
Lean blocks are copied from [`TutorialExamples.lean`](TutorialExamples.lean),
which is checked with `lake env lean docs/TutorialExamples.lean`.

Source locations are given as files plus the tactic or lemma name (grep for
`"wp_auto"`, `theorem wp_mapInsert`, ...). The docstrings in those files are
authoritative.

---

## 0. Layout of the program proofs

The proofs of Go packages (everything under `Perennial/Proof/` but the framework
files `ProofPrelude`, `GrovePrelude`, `TokSet`) follow one
discipline, so that every Go function has exactly one specification, at a
predictable place, and every proof sees only the *specifications* of what it
calls. For a Go package with directory `P` (its path as under `Perennial/Code/`:
`sync`, `sync/atomic`, `github_com/goose_lang/std`):

| File | Contents |
|:--|:--|
| `Perennial/Spec/P/F.lean` | the one Hoare triple of the Go function or method `F`: `abbrev <F>.spec : Prop` |
| `Perennial/Proof/P/F.lean` | `theorem <F>.wp_proof (callee specs) : <F>.spec`; `axiom` at the trust boundary |
| `Perennial/Proof/P/Base.lean`, other UpperCamelCase files | shared definitions: `isPkgInit`, predicates, ghost state, pure lemmas |
| `Perennial/Proof/P/Link.lean` | **generated** by `etc/gen-link.py`: every proof applied to its callees' results |
| `Perennial/Proof/P/Results.lean` | (optional) what is derived from the linked results: variants of a spec, interface lemmas |
| `Perennial/Proof/P.lean` | the package's umbrella, the module clients import: the shared files, `Link`, `Results` |

* **File names.** `F` is the function's name (`Join.lean`), `T__M` for a method `M`
  of `T` with either receiver (`Mutex__Lock.lean`), `initialize` for the package's
  `initialize'`. Of two names that differ only in case, the lower-case one gets a
  trailing `_` (`errors/is_.lean` next to `errors/Is.lean`), for case-insensitive
  file systems.
* **Names.** The spec is declared with its full name below `Perennial`
  (`abbrev sync.Mutex.Lock.spec`), which opens the package's namespace for its
  body. `Link.lean` names the result of `<pre>.<f>.spec` `<pre>.wp_<f>`:
  `sync.Mutex.wp_Lock`, `strings.wp_Join`, `sync.wp_initialize'`. Clients use
  these, from the umbrella.
* **Statements.** A spec is `∀ binders, {{ P }} e {{ Q }}`, all its binders
  (implicit and instance ones too) in the `∀`; the section variables are only the
  instance block (`[GooseExts] [GooseSemantics] [GooseInterp]`, `go_gctx`, `hlc`, `GF`, `hG`, `sem`, `package_sem`,
  and instances such as `[StorageModel GF]`). `Link.lean` applies a spec as
  `X.spec (GF := GF) (hG := hG)`.
* **Callees are hypotheses.** A proof takes the spec of every Go function it calls
  (of its own package or another) as a hypothesis, `(wp_Lock : sync.Mutex.Lock.spec
  (GF := GF) (hG := hG))`, and uses it with `wp_apply wp_Lock`. It imports its own
  Spec file, its callees' Spec files and shared files, never another function's
  proof, a `Link.lean` or an umbrella; so a proof is checked against the
  specifications of its callees only, and the proofs build in parallel. A shared
  lemma that needs a spec takes it as a hypothesis too (named `X_of`). What is not a
  Go function of the package (a builtin such as `len`, a closure, a goose-generated
  pointer-receiver wrapper, the framework's lemmas) is an ordinary lemma, used
  directly.
* **One triple per function.** A second triple of the same function (a special
  case, a weaker or a differently packaged form) is derived from the spec, in
  `Results.lean` under its own name, or as an `X_of` lemma if a proof needs it.
* **Recursion** is proved inside the function's own proof (Löb induction); a proof
  never takes its own spec as a hypothesis, and `etc/gen-link.py` rejects
  circular hypotheses.

`etc/gen-link.py [PKG...]` regenerates the `Link.lean` files and checks the
layout: one spec per Spec file and one proof per Proof file, matching file names,
a proof for every spec, the imports above, no circular hypotheses, no file names
that clash case-insensitively. `etc/gen-link.py --check` (run by `etc/land.sh
prepare`) only checks. `Perennial/Proof/strings/` and `Perennial/Spec/strings/`
are a small complete example; `Perennial/Proof/sync/` a larger one.

Write a proof as `theorem X.wp_proof … : X.spec … := fun args => by …` rather than
`:= by intro args; …`: after `intro`, `wp_apply` can fail without an error and
leave a `sorry` (the theorem then only warns "declaration uses `sorry`").

---

## 1. Specifications

### Texan triples

```
{{ P }} e {{ (x : T) (y : U), RET v; Q }}
{{ P }} e @ s; E {{ RET v; Q }}          -- with stuckness and mask
```

is notation (from iris-lean's `Iris/BI/WeakestPre.lean`) for

```
⊢ ∀ Φ, P -∗ ▷ (∀ x y, Q -∗ Φ v) -∗ WP e {{ Φ }}
```

Inside `iprop(...)` (e.g. as an argument of another spec) a triple means
`□ (∀ Φ, ...)`, so a triple is persistent. Some proofs state specs directly in
the wand form, which `wp_start` handles too (`Perennial/Spec/sync/runtime_Semacquire.lean`):

```
⊢ ∀ Φ : val → IProp GF, iprop(isPkgInit pkg_id.sync ∗ isSema sema γ N) -∗
    (|={⊤ \ ↑N,∅}=> ...) -∗ WP (App (Val (@! runtime_Semacquire)) (Val #sema)) {{ Φ }}
```

### Expressions

| Lean | Meaning |
|:--|:--|
| `@! F` | `#(functions F [])`, the function `F` (a `GoString` like `go!"sort.Search"`) |
| `r @!! T @!! go!"m"` | `#(methods T go!"m" #r)`, method `m` of `r : T` |
| `(App (App (Val f) (Val #x)) (Val #y))` | the call `f x y` |
| `#x` | `intoVal x`: Lean value to GooseLang `val` |
| `PairV #a #b` | multiple return values `(a, b)` |
| `gl(let: "x" := e1 in e2)` | GooseLang term syntax (see `Perennial/GooseLang/Notation.lean`) |
| `![t] e`, `e1 <-[t] e2` | typed load and store |

### Points-to and resources

| Notation | Meaning | File |
|:--|:--|:--|
| `l ↦ v`, `l ↦{dq} v`, `l ↦□ v` | typed points-to (`typedPointsto l v dq`) | `Golang/Theory/PostLifting.lean` |
| `l.[S, go!"f"]` | address of field `f` of the struct at `l` | `Golang/Defn/PostLang.lean` |
| `s ↦* vs`, `s ↦*{dq} vs` | slice points-to (`ownSlice`) | `Golang/Theory/Slice.lean` |
| `ownSliceCap V s dq` | ownership of the capacity beyond the length | `Golang/Theory/Slice.lean` |
| `m ↦$ mv`, `m ↦${dq} mv`, `m ↦$□ mv` | map points-to (`ownMap`), `mv : gmap K V` | `Golang/Theory/Map.lean` |
| `isPkgInit (PROP := IProp GF) pkg` | package `pkg` is initialized | `Golang/Theory/Pkg.lean` |
| `"H" ∷ P` | named proposition (for `iNamed`) | `Helpers/NamedProps.lean` |

### Words, maps, lists

`w64 = BitVec 64` etc.; `W64 3` is a literal; `uint.Z x = (x.toNat : Int)`,
`sint.Z x = x.toInt`, `uint.nat`, `sint.nat`. Maps are `Perennial.gmap K V`
(`m !! k`, `<[k := v]> m`, `{[k := v]}`, `GMap.delete k m`); on lists, `l !! i`
is `l[i]?` and `<[i := v]> l` is `l.set i v`. `go!"abc"` is a `GoString` (a
`List w8`). See `README.md`.

### Sealing

Sealed (opaque) definitions are written

```
def isMutexDef (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF) : IProp GF :=
  isLock γ (structFieldRef sync.Mutex go!"mu" m) R
@[irreducible] def isMutex (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF) : IProp GF :=
  isMutexDef γ m R
theorem isMutex_unseal : @isMutex = @isMutexDef := by funext; with_unfolding_all rfl
```

(`Perennial/Proof/sync/Base.lean`) and unfolded in proofs with
`simp only [isMutex_unseal, isMutexDef]`. Typeclass facts (`Persistent`,
`Timeless`) are proved by unsealing and `infer_instance`.

---

## 2. WP tactics

All of these work on an Iris proof mode goal whose conclusion is a GooseLang
`WP`. They fail (never leave a `sorry`) when an argument does not elaborate.

### `wp_start`, `wp_start as pat`, `wp_start_folded as pat`

`Perennial/Golang/Theory/Auto.lean`. Begin the proof of a Texan triple (or of
the wand form above):

1. `iintro %Φ Hpre HΦ` (after an `imodintro` if the goal is `□ ...`);
2. move the `isPkgInit` conjuncts at the front of `Hpre` to the intuitionistic
   context, named `Hpkg`, `Hpkg2`, ... (used by `iPkgInit`);
3. destruct the rest with `pat` (an iris-lean cases pattern), or keep it as
   `Hpre`;
4. `wp_start` only: unfold the called function (`wp_func_call`) or method
   (`wp_method_call`) and take the call step (`wp_call`).

Use `wp_start_folded` to prove a spec of a closure or a function value that
should not be unfolded (e.g. `predImplements_adapt` in
`Perennial/Proof/sort/SearchBasics.lean`).

Proof state of `S.wp_writeB'` before `wp_start as Hs`:

```
⊢ ⊢
    ∀ Φ,
      isPkgInit pkg ∗ s ↦ v -∗
        ▷ (s ↦ { a' := v.a', b' := two, c' := v.c' } -∗ Φ #()) -∗
          WP (#(methods S.PointerType [119#8, 114#8, 105#8, 116#8, 101#8, 66#8] #s) #two) {{ Φ }}
```

after it:

```
  ∗HΦ : s ↦ { a' := v.a', b' := two, c' := v.c' } -∗ Φ #()
  □Hpkg : isPkgInit pkg
  ∗Hs : s ↦ v
  ⊢
  WP
    (exceptionDo
        (let: "s" := (GoAlloc S.PointerType) #s in
          let: "two" := (GoAlloc TwoInts) #two in
            Let (BNamed "$r0") (![TwoInts] "two")
              (do: (StructFieldRef S [98#8]) ![S.PointerType] "s" <-[TwoInts] "$r0")) ;;
      #())
    {{ Φ }}
```

and after `wp_auto`:

```
  ∗HΦ : s ↦ { a' := v.a', b' := two, c' := v.c' } -∗ Φ #()
  □Hpkg : isPkgInit pkg
  ∗Hs : s ↦ { a' := v.a', b' := two, c' := v.c' }
  ⊢ Φ #()
```

(`GoString` literals are displayed as byte lists: `[98#8]` is `go!"b"`.)

### `wp_func_call`, `wp_method_call`

`Auto.lean`. Rewrite the next `#(functions f ts)` (resp. `#(methods t m v)`)
with its `FuncUnfold` (resp. `MethodUnfold`) instance from the package's
`Assumptions`. `wp_func_call` only rewrites the WP expression, choosing the
innermost call in evaluation position (else the first occurrence). Follow with
`wp_call`. Use them to step into a function that has no spec.

### `wp_auto`, `wp_auto_lc n`

`Auto.lean`. Repeatedly: pure steps (`wp_pures`), loads (`wp_load`), stores
(`wp_store`) and allocations bound by `let:` (`wp_alloc_auto`, naming Go
variable `x`'s cell `x_ptr` and its points-to `x`); when the expression becomes
a value, continue in the postcondition. At the end it clears the points-to
facts of local variables that no longer occur. **Fails if no progress is
made.** `wp_auto_lc n` also produces later credits `Hlc1 ... Hlcn` from the
first `n` pure steps (fails if there are fewer).

It stops at: calls of functions (use `wp_apply`, or `wp_func_call; wp_call`),
`if:` on a non-literal condition (`wp_if_destruct`), loops (`wp_for`),
and anonymous allocations (`wp_alloc`, `wp_alloc_anon`). With `goose.wp.extras`
(the default) it also stores function literals, unfolds blocking package
constants and steps into calls of implementation constants `Foo.impl v` (as left
by `wp_method_call`/`wp_func_call`). It only clears the points-to facts of Go
local variables (`x_ptr`), not of other locations.

### `wp_pures`, `wp_pure [pat]`, `wp_pure_lc H`, `wp_expr_simp`

`Perennial/Golang/Theory/ProofMode.lean`. `wp_pures` takes all pure steps
(`PureWp` instances: beta, `if:` on literals, pair projections, deterministic
Go instructions, `exceptionSeq`, ...) and simplifies substitutions; never
fails. An array literal `[n]T{v₀, v₁, ...}` whose elements are all values of the
element type `T` becomes `#(array.mk n [v₀, v₁, ...])` (padded with zero values
up to `n`) in one step (`pure_wp_array_lit`, `Golang/Theory/ArrayLit.lean`). So does
one that gives all `n` elements as composite literals (`[n]T{{a, b}, {c, d}, ...}`), each
evaluating purely to a value: each shape of element is evaluated once
(`pure_wp_array_lit_lits`); any other literal is stepped through its `ArraySet` chain. `wp_pure` takes one step, leaving unsolved side conditions as goals;
`wp_pure (if: _ then _ else _)` steps a redex matching a GooseLang pattern.
`wp_pure_lc H` keeps the later credit as `H : £ 1`. `wp_expr_simp` only
simplifies the expression.

### `wp_call`, `wp_call_lc H`

`ProofMode.lean`. Beta-reduce the application `fv v` at the head, where `fv`
unfolds to a `rec:`/`λ:` (e.g. a `F.impl` constant), then `wp_pures`.

### `wp_bind [pat]`

`ProofMode.lean`. `wp_bind e` focuses `WP K[e'] {{ Φ }}` on the outermost
subexpression `e'` in evaluation position matching the pattern `e` (holes `_`),
giving `WP e' {{ v, WP K[v] {{ Φ }} }}`; e.g. `wp_bind (CmpXchg _ _ _)` before
opening an invariant. Without argument: the next "interesting" operation. `wp_apply` binds automatically.

### `wp_apply lem $$ spats as pats`

`Auto.lean`. Options, written right after `wp_apply`: `wp_apply +noauto lem ...`
(introduce `pats` but do not run `wp_auto`: the goal is `WP K[v] {{ Φ }}` right
after the call, e.g. to `imod` an update the spec returns; to eliminate an update
in the spec's own postcondition first `iapply wp_fupd`), `wp_apply (lc := n) lem
...` (the final `wp_auto` produces `n` credits `Hlc1 ... Hlcn`, and fails if there
are fewer pure steps). `with` is a synonym of `as`.

1. Apply `lem` (a Lean lemma, possibly with explicit arguments, or an Iris
   hypothesis) to the first subexpression in evaluation position where it fits,
   binding the context. If it does not fit, run
   `wp_pures` and try again.
2. Strip a leading `▷` from the premise goals and close trivial ones; solve
   `isPkgInit` premises (`iPkgInit`); close pure side conditions without
   metavariables (e.g. a bounds check `0 ≤ 0`) with `decide` or `word`. If the
   spec does not apply because an argument is a function literal `RecV ..` where
   the spec expects a `GoFunc`, it is retried after `wp_func_lits`.
3. Introduce `pats` (iris-lean intro patterns) in the continuation (the
   introduced hypotheses are simplified with the WP simp set, so that they agree
   with the expression, e.g. `W64 (go.arrayLiteralSize [..])`) and run
   `wp_auto` on it.

Premise goals created by `[...]` spec patterns come before the continuation:

```
wp_apply wp_load_slice_index s (sint.Z i) vs _ x Hi.1 $$ [Hs] with Hs
· iframe; ipureintro; exact Hx_lookup        -- the precondition
-- continuation, with `Hs` reintroduced
```

Specialization patterns are iris-lean's (see `IRIS_PROOF_MODE.md`) except the
`[H] as name` form. To pass Lean arguments to an Iris hypothesis `IH`, use pure
patterns: `wp_apply IH $$ %x %y [H]`. If the continuation still contains
metavariables (e.g. an output not yet determined), `as` patterns may not be
introduced; then `iintro` by hand (see `wp_wrapUnwrapInt` in
`Perennial/Proof/.../examples/unittest.lean`). If the spec closes the goal, use
`wp_apply_core`.

### `wp_apply_core lem $$ spats`

`ProofMode.lean`. Step 1 only: no `isPkgInit` solving, no introduction, no
automation. The last goal is the continuation `∀ x, Q -∗ WP K[v] {{ Φ }}`.

### `wp_load`, `wp_store`, `wp_alloc l as H`, `wp_alloc_auto`

`Perennial/Golang/Theory/Mem.lean`. `wp_load` performs `![t] #l` using a
hypothesis `l ↦{dq} v` or one from which it can be accessed (an `Access`
instance, e.g. the struct points-to for a field address). `wp_store` needs full
ownership and updates the hypothesis. `wp_alloc l as H` introduces `l` and
`H : l ↦ v`. `wp_alloc_auto` names a `let:`-bound allocation after its
variable, and otherwise does an anonymous allocation with inaccessible names.

### `wp_if_destruct`

`Auto.lean`. Case split on the condition of the `if:` at the head of the
expression — a `decide P` or a Boolean variable `#b` — then `wp_pures`,
`cleanup_bool_decide` and `wp_auto`. For `decide P` the case hypothesis is
`Hif : P` / `Hif : ¬P` (accessible). An equation `x = e` (or `e = x`) between a
variable `x` and a term `e` that is not a variable (e.g. `x = W64 0`) is
substituted; an equation between two variables (`i = n`) is kept as `Hif` (use
`subst Hif` if wanted). For `#b` it does `cases b`. If there is no head `if:`, it falls
back to the first `decide` in the expression, then in the goal.

### `wp_join R`, `wp_join_done`

`Perennial/Golang/Theory/Join.lean`. Prove the code after a case split once.
After `wp_if_destruct` (or `cases s`, `by_cases`, ...) every goal contains the
rest of the function and re-verifies it; `wp_join R` instead binds the head
`if:` (or another subexpression, see `at`), asks for a common intermediate
assertion `R : IProp GF` (may be `∃ x, ...`), and leaves

1. the cases of the bound expression only, with postcondition
   `fun v => ⌜v = v₀⌝ ∗ R` (`v₀ = executeVal` for an `if` statement that falls
   through; `(v := #false)` for an expression such as a `&&`);
2. the continuation `R -∗ WP K[v₀] {{ Φ }}`, proved once.

```
wp_join R with [H1 H2] as pats       -- H1 H2 go to the cases ([-HΦ]: all but HΦ)
wp_join with [v w delta]             -- frame mode: R := the listed hypotheses, unchanged
wp_join (v := #false) R ...          -- the join value
wp_join (Q := fun v => ...) ...      -- general postcondition (continuation ∀ v, Q v -∗ ...)
wp_join R at (pat) ...               -- bind the outermost match of a goose pattern
wp_join R at next ... / at next 3    -- bind the next statement / next 3 statements
```

With the default binding it runs `wp_if_destruct` on the `if:` and then
`wp_join_done` in every case that reached the join value: `wp_join_done` turns
`⌜v₀ = v₀⌝ ∗ R` (or `True ∗ R`) into `R` and closes it when `iframe` does, so
the remaining case goals are those that need work (`iexists ..; iframe;
ipureintro; ...`, or more code ending in `wp_join_done`). With `at`, no case
split is done: case split yourself inside the bound goal — this is how a case
split on ghost or pure state (`cases s`, `rcases`) is joined before a common
tail. With `as pats` (or in frame mode) the continuation introduces `R` and
runs `wp_auto`. Statements are left-nested (`(s₁ ;;; s₂) ;;; s₃`), so `at next n`
binds `s₁ … sₙ`; a declaration `x := e` scopes over the rest of its block and
ends the statements that can be bound.

Example (`docs/TutorialExamples.lean`, `wp_ifJoinDemo'`): the first `if` of
`ifJoinDemo` is joined at "`arr` is some slice", so the second `if` is proved
once:

```
wp_join iprop(∃ (sl : GoSlice) (xs : List w64),
    arr_ptr ↦ sl ∗ sl ↦* xs ∗ ownSliceCap w64 sl (DFrac.own 1))
  with [arr Hz Hzcap] as ⟨%sl1, %xs, arr, Hz, Hzcap⟩
· append_lit          -- `arg1 = true`; the `false` case was closed by `iframe`
  wp_join_done
wp_if_destruct        -- the rest of the function, once
...
```

Other uses: `WaitGroup.wp_Add` (frame mode, the `w != 0 && delta > 0 && ...`
panic checks), `wp_siftDownCmpFunc` (existential witness `c` from three cases).
Where to join: after a case split whose cases fall through to the same code
(`if` statements without `return`, `&&`/`||` conditions, `switch` cases that
do not return). It does not help when every case runs its own code to the end
of the function (e.g. a `switch` whose cases all `return`, as in the channel
model's `TryReceive`): there is no common tail.
`wp_if_join asn with [pat]` (`Perennial/Golang/Theory/IfJoin.lean`) takes a
general `asn : val → IProp`; prefer `wp_join R` when it applies.

### `wp_for`, `wp_for HI`, `wp_for_post`

`Auto.lean`, `Perennial/Golang/Theory/Loop.lean`. `wp_for` binds the `doFor`
loop at the head and applies `wp_for` with the **whole spatial context** as the
invariant (`iNamedAccu`), then `wp_auto` and `cleanup_bool_decide`. The goal is
then

```
if decide (cond) = true then WP body {{ forPostcondition ... }} else Φ executeVal
```

so the next step is usually `wp_if_destruct`. `wp_for HI` also `iNamed`s `HI`,
the hypothesis holding your loop invariant (`ihave HI : (∃ i, ...) $$ [..]`).
Hypotheses you do not want in the invariant must be cleared or framed away
before `wp_for`.

`wp_for_post` proves a `forPostcondition` goal at the end of an iteration with
`wp_for_post_do` (fall-through: then the post statement runs, e.g. `i++`),
`wp_for_post_continue`, `wp_for_post_break`, `wp_for_post_return`,
`wp_for_post_panic` or `wp_for_post_labeled` (below), then runs
`wp_auto`. After it, re-establish the invariant (`iframe; iexists ...; ...`).

Range loops are `for:` loops too: `slice.forRange`, and for arrays
`array.forRange n t` (over an array value), `array.forRangePtr n t` (over a
pointer to an array) and `array.forRangeIndex n` (no value variable), unfold to
their `for:` loop by `wp_auto` (`Theory/Array.lean`), whose counter is an extra
`int` points-to in the context. A `break` in a case body of a `switch`, type
switch or `select` ends that statement: Goose wraps such a statement in
`catchBreak`, which `wp_auto` steps through (`break:` becomes `do:`; the
`pure_catch_break_*` instances in `Theory/Loop.lean`).

`break L` and `continue L` are `doBreakTo #"L"` and `doContinueTo #"L"`, whose
outcomes `breakToVal L` and `continueToVal L` every loop, `switch` and `select`
passes outward unchanged. Goose wraps the body of a loop labeled `L` in
`catchLabel #"L"`, which turns them into `break` and `continue` of that loop
(so `continue L` runs its post statement), and a labeled `switch` or `select`
in `catchBreak (catchLabel #"L" ...)`; `wp_auto` steps through both
(`pure_catch_label_*`). In an inner loop that `break L` or `continue L` leaves,
`wp_for_post` proves the body's `forPostcondition` with `wp_for_post_labeled`
(the loop ends with that outcome), and the proof continues in the enclosing
loop's body. Example: `labeledContinue` in the semantics tests.

A range over a string is `string.forRange s body` (`Golang/Defn/String.lean`): a
`for:` loop over a byte index whose iteration decodes the rune at the index with
the Go model `strings.DecodeRune` (Go's `runtime.decoderune`: `U+FFFD` and one
byte for invalid UTF-8), moves the index past it, then runs `body` with the
start index and the rune. Its iterations are `go.runes s : List (Nat × w32)`
(index and rune, from `go.decodeRune`, which computes the words Go's decoder
does; `wp_auto` evaluates it on literals). Prove it with `wp_string_for_range s
body P` (`Golang/Theory/String.lean`), an invariant `P i` over the iterations
done: the body runs at `(go.runes s)[i] = (k, r)` from `P i` and ends in
`forRangePostcondition (P (i + 1)) Φ` (`forRangePostcondition_do`, `_continue`,
`_break`, `_return`), and the loop ends with `P (go.runes s).length`. Apply it
with `wp_apply`, which turns the body literal into a `GoFunc`; the body's
proof steps into it with `wp_auto`. Example: `countRune` in the semantics
tests (`range_string.go`).

A range over a function, `for k, v := range f`, is `func.forRange n f body`
(`Golang/Defn/Loop.lean`), where `n` is the number of parameters of the yield
function and `body` is the loop body as a function of the iteration values. It
calls `f` with a yield function, each call of which runs `body` once and returns
`true` unless the body ended with `break` or `return`. A cell tracks whether the
yield function may be called: a call after it returned `false`, after the loop
or from the body, and `f` returning while the body runs, are undefined behavior
(Go panics). A `return` in the body assigns the function's result variables
(see "Results") and ends the loop; the function returns once `f` returns, with
the values the result variables have then, as in Go. Unfold it with
`func.forRange_unseal`.

An iterator (`iter.Seq[E]`) is specified by `iter.SeqRuns f R ok`
(`Golang/Theory/RangeFunc.lean`): run with the resource `R` and a yield function,
`f` chooses a list `xs` with `ok xs` and calls yield on its elements in order until
one call returns `false`, then gives `R` back; the caller's yield invariant is
chosen once `xs` is known. `maps.Keys`/`maps.Values` return such iterators
(`□ ∀ dq M, iter.SeqRuns f (m ↦${dq} M) ..`), and `slices.AppendSeq`, `Collect`
and `Sorted` take one. A range over one (`n = 1`) is proved with
`wp_func_for_range1 f R ok body Φ`: from `iter.SeqRuns f R ok` and `R`, given `xs`,
an invariant `P i` over the elements done, with the body at `xs[i]` ending in
`forMapPostcondition (P (i + 1)) (fun v => R -∗ Φ v)`. Example: `slices.AppendSeq`
(`Proof/slices/AppendSeq.lean`).

Each iteration of a loop has its own iteration variables. Goose shares one
variable among the iterations unless that is observable, that is, unless the
loop captures the variable in a function literal or takes its address (`&x`,
slicing an array, a pointer-receiver method call). A range loop then allocates
its variables in the body, so each iteration has a fresh points-to. A
three-clause loop keeps the address of the current iteration's variable `x` in
a cell `«$iter_x»`, which the condition and body load; the post statement first
replaces it by a copy (the next iteration's variable) and runs with the copy as
`x`. The invariant quantifies over the current pointer (`∃ p, «$iter_x_ptr» ↦ p
∗ p ↦ v`), and earlier iterations' variables stay in the context
(`wp_testLoopVarCapture`, `Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/semantics/testLoopVarCapture.lean`).

Proof state of `wp_intSliceLoop'` after `wp_for HI` (abbreviated):

```
Hlen : vs.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len
i : w64
Hi : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z s.len
⊢
  ∗HΦ : s ↦* vs -∗ Φ #(sum_w64 vs)
  ∗Hs : s ↦* vs
  ∗xs : xs_ptr ↦ s
  ∗i : i_ptr ↦ i
  ∗sum : sum_ptr ↦ sum_w64 (List.take (sint.nat i) vs)
  ⊢
  if decide (sint.Z i < sint.Z s.len) = true then
    WP (... loop body ...)
      {{ forPostcondition Stuckness.NotStuck ⊤ (λ: <>, do: #i_ptr <-[go.int] ...)
            iprop("HΦ" ∷ ... ∗ "Hs" ∷ s ↦* vs ∗ "xs" ∷ xs_ptr ↦ s ∗ "HI" ∷ ∃ i, ...)
            fun v => WP (exceptionDo (v ;;; let: "$r0" := ![go.uint64] #sum_ptr in
              do: #«$res0_ptr» <-[go.uint64] "$r0" ;;; return: #()) ;; ![go.uint64] #«$res0_ptr») {{ Φ }} }}
  else ...
```

### `wp_end`

`Auto.lean`. `wp_pures`, `imodintro`s, then `iapply HΦ` (or `HPost`), then try
`iframe; done`, `itrivial`, `ipureintro; trivial`. If applying `HΦ` fails, its
error is reported; otherwise remaining goals are left to you (often
`ipureintro; word`).

### Options

| Option | Default | Effect |
|:--|:--|:--|
| `goose.wp.extras` | `true` | `wp_auto` stores function literals as `#(func.mk ..)` and unfolds blocking package constants; `wp_pures`/`wp_auto` reduce `match`es on constructors and projections of constructors (`(zero_val S).f'`, `(interface.mk t v).v`, `zero_val` of base types), stop at slice composite literals (the list of `[]T{a, b}` comes out as `[a, b]`) and use the `goose_wp_simp_extra` simp set (`decide` with classical instances, `#a = #b` for injective `intoVal`, `go.GoType` equalities, `ite` on closed conditions, ...); `wp_func_call` finds `FuncUnfold f (List.replicate n t)` for `[t, .., t]` |
| `goose.wp.fvAnnot` | `true` | `wp_auto` annotates the continuations of the function with their free variables (`fvClosed`, removed before the goal is shown), so that substituting a `let:`-bound temporary is proved in constant size instead of by a proof of the size of the rest of the function (linear instead of quadratic kernel time in the length of a function) |
| `goose.wp.letRun` | `2` | `wp_pures`/`wp_auto` step through a run of at least this many `let:`s (or `;;`s) of values at once, extending an environment (`substEnv`, `Golang/Theory/SubstEnv.lean`) in constant size per `let:` and substituting it into the body after the run once (instead of substituting each `let:` into the rest of the run); `0` disables this |
| `goose.wp.letRunIndexed` | `64` | in such a run of at least this many `let:`s whose names are increasing (goose's `$v0`, `$v1`, ...: `runNamesDesc`, checked by the kernel once per run), a variable of the body is looked up by its position in the run (`envRun_lookup`, `SubstEnv.lean`) instead of binding by binding, which proves a name disequality per newer binding (quadratic in the run's length); `0` disables this |
| `goose.wp.unfoldSliceLiterals` | `false` | let `wp_pures` step slice composite literals instead of stopping (normally use `wp_slice_literal`) |

Use them as `set_option goose.wp.extras false in` before a declaration (to get
the old behaviour).

---

## 3. Perennial proof mode helpers

| Tactic | Description | File |
|:--|:--|:--|
| `iNamed H` | destruct existentials and the `∗`-spine of named conjuncts of `H`, naming them; unfolds the head definition unless `@[irreducible]` (but never an `if`/`match`: case split first); works under a `▷` (e.g. after `iinv`; the conjuncts keep the `▷`); `"*"` destructs a conjunct recursively; the unnamed rest keeps the name `H` unless a conjunct is called `H` (then `Hrest`) | `Helpers/NamedProps.lean` |
| `iNamed 1` | introduce the premise of a wand and `iNamed` it | same |
| `iNamedPrefix H "pre"`, `iNamedSuffix H "suf"` | `iNamed`, renaming | same |
| `iNamedDestruct H` | `iNamed` without destructing existentials | same |
| `iNamedAccu` | solve a metavariable goal with the named spatial context | same |
| `iFrameNamed` | frame each named conjunct with the hypothesis of the same name | same |
| `iExactEq H` | prove `Q` from `H : P`, leaving `P = Q` | same |
| `iStructNamed H` | split `H : l ↦{dq} (v : S)` into field points-tos named after the fields | `Golang/Theory/PostLifting.lean` |
| `iStructNamedPrefix H "p"`, `iStructNamedSuffix H "s"` | with renaming | same |
| `ipersist H` | turn `H : l ↦ v` (or anything with `UpdateIntoPersistently`) into persistent `H : l ↦□ v`; needs an update in the goal (a WP is fine) | `GooseLang/IPersist.lean` |
| `iPkgInit` | solve an `isPkgInit` (or `isPkgInitSome`) goal or such conjuncts at the front of a `∗` goal from the intuitionistic context | `Golang/Theory/Pkg.lean` |
| `solve_pkg_init` | solve one `isPkgInit pkg` or `isPkgInitSome pkg` goal (also through the dependencies of other packages' `isPkgInit` and `isPkgInitSome`) | same |
| `isPkgInit_unfold`, `is_pkg_init_finish` | unfold `isPkgInit` in the goal; finish a `wp_initialize'` proof | `Golang/Theory/Auto.lean` |
| `cleanup_bool_decide` | simplify `if decide (#(decide P) = #true)` and friends | `Golang/Theory/Auto.lean` |
| `solve_ndisj` | prove namespace mask conditions (`↑(N.@"a") ⊆ ⊤ ∖ ↑(N.@"b")`, `⊤ ∖ ↑N ⊆ ⊤ ∖ ↑(N.@x)`, `↑(N.@"a") ## ↑(N.@"b")`, using mask hypotheses); `iinv` discharges its mask side condition with it | `Golang/Theory/IrisTactics.lean` |
| `iinv H with pat Hclose` | iris-lean's `iinv`, re-implemented: mask side conditions by `solve_ndisj`, no `simp [*]` (no deep recursion with word facts), an error (suggesting `wp_bind`) on a non-atomic WP | same |
| `wp_func_lits` | rewrite function literal values `RecV f x e` in the WP expression to `#(func.mk f x e)` (`wp_apply` tries it when a spec does not apply, e.g. `wp_mapInsert` of a closure) | `Golang/Theory/Auto.lean` |
| `wp_alloc_anon` | an allocation not bound by `let:` (e.g. `&S{..}`), inaccessible names | `Golang/Theory/Mem.lean` |
| `wp_if_angelic` | for the head `if: #(decide P) then e else AngelicExit #()`: continue with `e` under a hypothesis `P` (introduce it with `iintro %H`) | `Golang/Theory/Auto.lean` |
| `no_sorry tac` | run `tac` without error recovery and fail if the proof would contain `sorry` (used by `word`, `list_solver`) | `Std/Word/Automation.lean` |
| `word_lit_simp` | evaluate `sint.Z`/`uint.Z`/`sint.nat`/`uint.nat` of word literals everywhere (`sint.Z (W64 7)` to `7`), keeping `W64 n` (a bare `simp` turns `W64 n` into `n#64`, which then no longer matches `W64 n` for `iframe`) | `Golang/Theory/TacticsSimp.lean` |
| `word`, `word_simp`, `len`, `list_elem l i as x` | arithmetic and lists (below) | `Std/Word/Automation.lean`, `Std/ListLen.lean` |

The generated files also use `solve_into_val_typed_struct` (one `wp_auto` pass, stepping
the field checks `if: .. else AngelicExit #()`), `solve_pointsto_access_struct` (linear in the
number of fields: the field is focused in the unfolded struct points-to, no framing),
`solve_typed_pointsto_dfractional`, `solve_typed_pointsto_timeless`,
`solve_typed_pointsto_agree` (instances for structs) and `solve_atomic_wps`.

### Arithmetic

```lean
example (x : w64) (h : uint.Z x < 10) : uint.Z (x + W64 1) = uint.Z x + 1 := by word
example (x y : w64) (h : sint.Z x ≤ sint.Z y) (h' : 0 ≤ sint.Z x) : 0 ≤ sint.Z y := by word
example (l : List Nat) (n : Nat) (h : n ≤ l.length) : (l.take n ++ [3]).length = n + 1 := by len
example (l : List w64) (h : 2 < l.length) : True := by
  list_elem l 2 as y          -- `y : w64` and `Hy_lookup : l[2]? = some y`
  trivial
```

* `word`: unfolds `uint.Z`, `sint.Z`, `W64` and `@[word_unfold]` definitions,
  adds `toInt`/`toNat` relations, rewrites `toNat` of BitVec operations to `Nat`
  arithmetic modulo `2^n`, and calls `omega`; then tries `bv_decide`. Closes the
  goal or fails. Good at linear arithmetic, treats products as atoms.
* `word_simp`: non-terminal; rewrites `uint.Z` of operations to `Int`
  arithmetic, discharging no-overflow side conditions with `word`.
* `len`: `simp only [len, uint.nat, uint.Z]` (the `@[len]` set) on hypotheses and
  goals that do not mention Iris entailments, then `word`; never fails. Extend
  with `attribute [len] foo_length`.
* `list_elem l i as x`: `x` and `Hx_lookup : l[i]? = some x`, the bound proved by
  `len`; `i : Nat` (write `sint.nat i` for a word index).

---

## 4. Specification lemmas

Specs take `isPkgInit` of their package; `wp_apply` discharges it.

### Memory (`Golang/Theory/Mem.lean`, `PostLifting.lean`)

| Lemma | |
|:--|:--|
| `wp_alloc`, `wp_store`, `IntoValTyped.wp_load` | typed allocation/store/load (used by the tactics; `wp_load` is not exported, write `IntoValTyped.wp_load`) |
| `wp_cmpxchg_suc`, `wp_cmpxchg_fail`, `wp_atomic_load`, `wp_atomic_swap` | one-cell atomic operations on typed points-to (`AtomicWps`: `bool`, `w8`, pointers) |
| `wp_load_bytes_typed`, `wp_swap_bytes_typed`, `wp_add_bytes_typed`, `wp_cmpxchg_bytes_suc_typed`, `wp_cmpxchg_bytes_fail_typed` | the integer atomics (`ByteAtomicWps`, `w64` and `w32`) |
| `typedPointstoDef_w64`, `_w32`, `_w16` | an integer or float of `w` bytes is `bytesPointsto l dq (natBytes w v.toNat)` (`GooseLang/LiftingBytes.lean`): its little-endian bytes, at any address |
| `typedPointsto_split` | struct points-to to fields (used by `iStructNamed`) |
| `wp_AngelicExit` | unreachable code |
| `wp_GoPrealloc`, `wp_GlobalAlloc` | low level allocation |

### Slices (`Golang/Theory/Slice.lean`)

| Lemma | |
|:--|:--|
| `ownSlice_len` | `s ↦*{dq} vs ⊢ ⌜vs.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len⌝` |
| `ownSlice_wf`, `ownSliceCap_wf` | `0 ≤ len ≤ cap` |
| `ownSlice_nil`, `ownSlice_empty`, `ownSlice_agree`, `ownSlice_persist` | |
| `ownSlice_split`, `ownSlice_combine`, `ownSlice_slice`, `ownSlice_elem_acc` | splitting and element access |
| `wp_load_slice_index s i vs dq v (hpos : 0 ≤ i)` | `{{ s ↦*{dq} vs ∗ ⌜vs[i.toNat]? = some v⌝ }} ![t] #(sliceIndexRef V i s) {{ RET #v; s ↦*{dq} vs }}` |
| `wp_store_slice_index` | `{{ s ↦* vs ∗ ⌜0 ≤ i ∧ i < vs.length⌝ }} ... {{ RET #(); s ↦* vs.set i.toNat v' }}` |
| `wp_slice_make2`, `wp_slice_make3` | `make([]T, n)`, `make([]T, n, c)` |
| `wp_slice_append`, `wp_slice_copy`, `wp_slice_clear` | `append`, `copy`, `clear` |
| `wp_slice_literal` | `[]T{...}` (`wp_auto` stops before it) |

### Maps (`Golang/Theory/Map.lean`)

| Lemma | |
|:--|:--|
| `wp_map_make1`, `wp_map_make2` | `make(map[K]V)`; give `(K := ..) (V := ..)` |
| `wp_mapInsert` | `{{ l ↦$ m }} ... {{ RET #(); l ↦$ <[k := v]> m }}` (needs `SafeMapKey`) |
| `wp_map_lookup1`, `wp_map_lookup2` | `m[k]`, `v, ok := m[k]`; the result is `(m !! k).getD (zero_val V)` (and `decide (m !! k).isSome`) |
| `wp_mapDelete`, `wp_map_clear`, `wp_map_for_range` | |
| `wp_map_clone` | `InternalMapClone` (the model of `maps.clone`): a fresh `l' ↦$ m` from `l ↦${dq} m`; callers use `maps.wp_Clone` (`Proof/maps`) |

Simplify lookups with `lookup_insert_eq`, `lookup_insert_ne`, `GMap.insert_empty`.

`SafeMapKey key_type k`: `k == k'` at `key_type` is `decide (k = k')` for every key `k'` the
map may hold (`MapKeys.keyOk`, all keys but for interfaces: `nil` or a pointer), and `k` can be
hashed (`wp_check_key`, by default proved by stepping the check, `InternalMapCheckKey`). Instance
search finds it for strictly comparable key types (`safeMapKey_of_go_eq`) and interface
pointers (`safeMapKey_interface_pointer`); a proof with other interface keys gives its own
`MapKeys GoInterface` instance (as `testConversionLiteral` does). Float keys have no
`SafeMapKey` (`NaN != NaN`).

### Control (`Golang/Theory/Loop.lean`, `Defer.lean`, `Assume.lean`, `GooseLang/Lifting.lean`)

| Lemma | |
|:--|:--|
| `wp_for`, `wp_for_post_do/continue/break/return/panic/labeled` | loops (used by the tactics) |
| `wp_with_defer` | functions with `defer` (introduce `%defer Hdefer`, see `Once.wp_doSlow`); the body runs under a `Catch` (see "Panics") |
| `wp_with_defer_recover`, `wp_recoverPanic` | functions whose deferred function literal or `F'deferred` calls `recover()` (introduce `%defer %pnc defer pnc`) and the `recover()` (of `$panic` or `$recover`) |
| `wp_panic`, `wp_unwind`, `wp_catch`, `wp_catch_panic`, `wp_catch_val` | panics (see "Panics") |
| `wp_fork` | `go` statements: `▷ WP e {{ v, ⌜v.isPanic = false⌝ }} -∗ ▷ Φ #() -∗ WP (Fork e) {{ Φ }}` |
| `wp_fork_tok`, `wp_ThreadExit` | `go` statements with thread tokens: the forking thread receives a `threadTok`, the forked thread `e ;; ThreadExit` must end with one; see "Thread tokens" |
| `wp_assume`, `wp_sumAssumeNoOverflow`, ... | `primitive.Assume*`; the model's overflow assumptions (`append`) are listed in `README.md`, "Model assumptions (overflow)" |
| `wp_package_init` | package initialization (in `wp_initialize'`) |

### `sync` (`import Perennial.Proof.sync`; specs in `Perennial/Spec/sync/`, `Perennial/Spec/sync/atomic/`)

| Lemma | |
|:--|:--|
| `sync.init_Mutex R E m` | `m ↦ zero_val Mutex -∗ ▷ R ={E}=∗ ∃ γ, isMutex γ m R` |
| `sync.Mutex.wp_Lock`, `Mutex.wp_Unlock`, `Mutex.wp_TryLock` | `Lock`: `{{ isMutex γ m R }} {{ ownMutex γ m ∗ R }}`; `Unlock` takes `ownMutex γ m ∗ ▷ R` |
| `sync.Mutex_is_Locker` | a `*Mutex` implements `Locker` (`Results.lean`) |
| `sync.wp_NewCond`, `Cond.wp_Wait`, `Cond.wp_Signal`, `Cond.wp_Broadcast` | condition variables (`Cond.wp_Wait_with`: on any `isLockerWith`) |
| `sync.init_Once`, `Once.wp_Do` | `sync.Once` |
| `sync.rwmutex.RWMutex.wp_*` | `RWMutex`, logically atomic (the specs); `sync.RWMutex.wp_*`: the guarded forms (`Results.lean`) |
| `sync.wp_runtime_Semacquire`, `wp_runtime_Semrelease` | runtime semaphores (atomic-update style specs) |
| `sync.atomic.wp_*` (`Uint64.wp_Load`, `Bool.wp_Store`, `wp_CompareAndSwapInt32`, ...) | `sync/atomic` |

### Other proved packages

Every package under `Perennial/Spec/` (`sort`, `slices`, `math`, `math/bits`,
`math/big`, `bytes`, `strings`, `errors`, `cmp`, `time`, `context`, `fmt`, `io`,
`encoding/binary`, `github_com/goose_lang/std`, ...); `import Perennial.Proof.<pkg>`
gives its results (`sort.wp_Search`, `sort.wp_SearchInts`, `sort.wp_Find`, the
`pdqsort` family, `math.big.ownInt`, `math.big.wp_NewInt`, ...).

### Interfaces and method sets (`Golang/Defn/MethodSet.lean`, `Golang/Theory/TypeSet.lean`)

A conversion to an interface, a type assertion `x.(I)` / `x.(I)` with `ok`, and
`errors.As`'s target check and match (the model of `internal/reflectlite`'s `Implements` and
`AssignableTo`, a type assertion through `internal/reflectcore.AssertOk`) depend on
`go.typeSetContains t I`: whether the dynamic type `t` implements `I`. Its method elements are decided by `methodSet t`, which the semantics
constrains by `go.MethodSetIs t ms` facts: goose emits, for every named type `T` of a
translated package (translated, types-only or axiomatized alike), the method sets of `T`
and `*T` as the Go type checker computes them (fields `method_set`, `ptr_method_set` of
`T.TypeAssumptions`, so of the package's `Assumptions`), and `go.InterfaceSemantics`
gives the empty method set of the types without methods (`go.NoMethods`: predeclared
types, slices, maps, ..., pointers to them, structs without embedded fields). Methods are
named by their Go id (an unexported method qualified by its package path, `"context.cancel"`),
in method sets and in interface types alike, and goose writes an interface type as all its
methods (those of embedded interfaces included). `go_type_set` (or `go_type_set at h`)
decides a goal `go.typeSetContains t I = b`:

```
example [errors.Assumptions] :
    go.typeSetContains (go.GoType.PointerType errors.errorString.ty) go.error = true := by
  go_type_set
example [errors.Assumptions] : go.typeSetContains errors.errorString.ty go.error = false := by
  go_type_set   -- `Error` has a pointer receiver
```

It also works with a named interface type of a user package (`Fooer.ty`: its
`UnderlyingDirectedEq` gives the interface's methods) and generic types (`Box.ty go.int`);
`Perennial/ProgramLogic/TypeSetTest.lean` has examples. What it cannot decide is left in
the goal: the method set of a type literal with embedded fields, of a type of a package
that is not translated, or an entry whose signature has a type goose does not support (a
method that is not translated may: `("Equal", none)`); then the entry still says that the
method exists. A type that the translation cannot name (of a package it does not import) is
written out in signatures as its descriptor's definition, `go.Named "<path>.<Name>" []`.
A type alias `A` always has a reducible descriptor `A.ty`, defined as the descriptor of the
type it denotes, whether its package's configuration translates, axiomatizes or trusts it
(`example : dep.A.ty = dep.X.ty := rfl` for `type A = X`); only when goose cannot translate
that type is an untranslated alias's `A.ty` opaque.

---

## 5. Patterns

### Specs for function arguments

A Go function value `f : GoFunc` is specified by a persistent Texan triple about
`App (Val #f) (Val #i)`; see `predImplements` in
`Perennial/Proof/sort/SearchBasics.lean` and its use in `Perennial/Proof/sort/Search.lean`, where the caller proves the triple for
a closure with `iintro %i; wp_start as ...; wp_auto; ...` and the callee uses it
with `wp_apply Hf $$ [I] with %r ⟨I, %Hf_result⟩`.

### Locks

```lean
/-- `func DoSomeLocking(l *sync.Mutex) { l.Lock(); l.Unlock() }`, for any lock
invariant `R`. -/
theorem wp_DoSomeLocking' [sync.Assumptions] (γ : internal.sync.LockNames) (l : Loc)
    (R : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isPkgInit (PROP := IProp GF) pkg_id.sync ∗
        sync.isMutex γ l R }}
      (App (Val (@! DoSomeLocking)) (Val #l))
    {{ RET #(); True }} := by
  wp_start as #Hm
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hm] as ⟨Hlocked, HR⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hm $Hlocked $HR]
  wp_end
```

### Goroutines

````lean
/-- ```go
func simpleSpawn() {
	l := new(sync.Mutex)
	v := new(uint64)
	go func() {
		l.Lock(); x := *v; if x > 0 { Skip() }; l.Unlock()
	}()
	l.Lock(); *v = 1; l.Unlock()
}
``` -/
theorem wp_simpleSpawn' [sync.Assumptions] :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isPkgInit (PROP := IProp GF) pkg_id.sync }}
      (App (Val (@! simpleSpawn)) (Val #()))
    {{ RET #(); True }} := by
  wp_start
  wp_auto
  -- both `new` allocations are bound to `$r0` by goose, so the mutex's location
  -- and points-to are inaccessible: name them (by position, then by type)
  rename_i mu_ptr
  irename : (mu_ptr ↦ zero_val Bool : IProp GF) => Hmu
  imod sync.init_Mutex iprop(∃ x : w64, «$r0_ptr» ↦ x) ⊤ mu_ptr $$ Hmu [«$r0»] with #Hlock
  · inext; iexists _; iexact «$r0»
  -- the local variables `l` and `v` are read by both goroutines
  ipersist l
  ipersist v
  wp_apply wp_fork $$ []
  · -- the spawned goroutine
    wp_auto
    wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, ⟨%x, Hx⟩⟩
    wp_if_destruct
    · wp_func_call   -- `Skip()`: unfold the function and step through it
      wp_call
      wp_auto
      wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hx]
      · iexists _; iexact Hx
      itrivial
    · wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hx]
      · iexists _; iexact Hx
      itrivial
  -- the main goroutine
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, ⟨%x, Hx⟩⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hx]
  · iexists _; iexact Hx
  wp_end
````

### Results

Goose translates every function the same way with respect to its results, as
the Go spec describes them: each result is a variable, allocated before the
body runs (a named result under its name, another as `$res0`, `$res1`, ...;
`$resI` is bound to result `I`'s variable in either case); a `return e1, e2`
evaluates `e1`, `e2`, assigns them to the result variables and ends the body
with `return: #()` (a bare `return` is `return: #()`); and the function's value
is read from the result variables after the wrapper (`exception_do`,
`with_defer:` or `with_defer_recover:`) returns, so after the deferred functions
have run:

```
let: "$res0" := GoAlloc go.int (GoZeroVal go.int #()) in
(exception_do (... let: "$r0" := e in do: "$res0" <-[go.int] "$r0" ;;; return: #())) ;;
![go.int] "$res0"
```

So a deferred function that assigns a named result changes what the function
returns, as in Go. In a proof, `wp_auto` allocates the result variables
(`r_ptr ↦ ...`, or `«$res0_ptr» ↦ ...`), runs the stores of the `return`, and
loads them at the end.

### Panics

A panic outcome is a value, `PanicV p` (`GooseLang/Lang.lean`): `panic(p)` with a
non-`nil` `p` steps to it (`wp_panic : Φ (PanicV #(interface.ok p)) ⊢
WP (@! go.panic #(interface.ok p)) {{ Φ }}`; `panic(nil)` is stuck, as Go panics
with a `*runtime.PanicNilError` there), and it unwinds
every evaluation frame but that of `Catch e h k`, which continues with `h p` (a
panic) or `k v` (a value). So a postcondition `Φ` also receives panics, while a
spec `{{ P }} e {{ RET v; Q }}` names a normal value (`#x` is never a panic,
`isPanic_intoVal`) and therefore excludes them. A spec that lets a function panic
says what `Φ (PanicV p)` it provides; after `wp_apply` of it, `wp_auto` takes the
panic through the caller's evaluation context (`wp_unwind`) up to a `Catch`.
A function with `defer`s runs its body under a `Catch` (`with_defer:`): the
deferred chain runs on both outcomes and a panic is raised again; if a deferred
function literal calls `recover()`, Goose emits `with_defer_recover:`, whose
`$panic` cell the handler sets and `recover()` (`recoverPanic`) reads and
clears, and the function then returns normally, with the values of its result
variables (see "Results" below)
(`Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/semantics/recoverNamed.lean` and its neighbours):

```lean
theorem wp_recoverNamed :
    {{ (True : IProp GF) }} (App (Val (@! recoverNamed)) (Val #()))
    {{ RET #(W64 42); True }} := by
  wp_start
  wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  wp_apply wp_panic                               -- unwinds to the handler
  wp_apply wp_recoverPanic $$ [$pnc] as pnc       -- in the deferred literal
  iapply HΦ
  itrivial
```

A function or method `F` whose own body calls `recover()` is translated only as
`F'deferred`, which takes the cell as an extra parameter `$recover` (after the
receiver), and is what `defer F(args)` (with `F` a function, or a method of a
concrete type) calls, as `F'deferred $panic args`. The ordinary `F` (called
directly, or deferred as a function value or an interface method) keeps its name
and method-set entries but has no `FuncUnfold`/`MethodUnfold`, so a proof cannot
use such a call (`KNOWN_LIMITATIONS.md`). The
spec of `F'deferred` takes the cell's points-to, which its proof reads with
`wp_recoverPanic`, and the deferring function's proof passes it `pnc`
(`recover_deferred.go`'s proofs, e.g. `methodRecover.lean`):

```lean
abbrev catcher.catch'deferred.spec : Prop :=
  ∀ (c res pnc : Loc) (s x w : w64),
    {{ (c.[catcher, go!"seen"] ↦ s : IProp GF) ∗ res ↦ x ∗ pnc ↦ interface.mkOk go.uint64 #w }}
      (App (App (Val (c @!! go.GoType.PointerType catcher.ty @!! go!"catch'deferred")) (Val #pnc))
        (Val #res))
    {{ RET #(); c.[catcher, go!"seen"] ↦ (s + W64 1) ∗ res ↦ w ∗ pnc ↦ (interface.nil : GoInterface) }}
-- methodRecover: `defer c.catch(&x); panic(uint64(7))`
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  iStructNamed «$r0»
  wp_apply wp_panic
  wp_apply wp_catch $$ [$seen $x $pnc] as ⟨seen, x, pnc⟩
```

A loop body that panics proves its `forPostcondition` with `wp_for_post`
(`wp_for_post_panic`). Run-time panics of builtins (`Panic "msg"`: an index out
of range, a failed type assertion, an integer division or remainder by zero, a
negative shift count) are stuck, not unwinding: proofs show they are unreachable
(`wp_PanicOp : ▷ False ⊢ WP (Panic msg)`). A division `x / y` steps to
`if uint.Z y = 0 then Panic "integer divide by zero" else #(x / y)` (`sint.Z` at
signed types): a literal divisor is decided by `wp_pures`, another needs
`rw [if_neg (show ¬ uint.Z y = 0 by ...)]`. A shift by a signed count goes
through `go.shiftCount` (`wp_shiftCount_int`).

**Binding a value needs it not to be a panic.** A step that binds or pairs a
value (a call, a `let:`, a pair, a Go instruction's argument, a frame holding an
evaluated operand) needs `v.isPanic = false`, since a panic would unwind it
instead. The tactics prove it for `#x`, `val` constructors (also behind
definitions such as `exceptionSeq`), `if`s of those and hypotheses
`h : v.isPanic = false` or `h : v = w` in the Lean context; for a generic
`v : val` from a postcondition, get one (`obtain ⟨x, rfl⟩ : ∃ x, v = #x`) or case
on `v.isPanic` (`val.isPanic_eq_true`). A postcondition `⌜v.isPanic = false⌝ ∗ Q`
reached at such a value becomes `Q` (and `⌜v.isPanic = false⌝` is closed by
`wp_auto` and `itrivial`).

**Goroutines must not panic.** `wp_fork` asks for `WP e {{ v, ⌜v.isPanic = false⌝ }}`
(`forkPost`), and `goose_adequacy` requires the main thread's postcondition `φ`
to exclude panics (`hφ : ∀ p, ¬ φ (PanicV p)`; a client with nothing to say
about the result takes `φ v := v.isPanic = false`, or `v = #()`). It concludes
that no thread of the execution has an unrecovered panic (`UnrecoveredPanic e`:
`e` is `PanicV p` under evaluation frames none of which is a `Catch`), whether
the thread has finished unwinding or is still unwinding when the execution
stops: an unrecovered panic, which kills a Go program, is a verification
failure. The proof (`goose_no_unrecovered_panic_blang`) unwinds such a thread
to `PanicV p` in the bounded language, where unwinding steps are plain and take
no fuel (`unrecoveredPanic_steps`), and then uses the postconditions of the
threads (`goose_adequacy_nopanic_blang`, iris-lean's `wp_strong_adequacy`), so
it needs no larger step bound and no thread bound for the extra steps.

### Ghost state and invariants

```lean
/-- The invariant owns half of a ghost variable `γ` holding a counter; the
other half is held by a client. (An `abbrev`, so that `iexists`/`icases` see
through it; for a `def`, `unfold counter_inv` first.) -/
abbrev counter_inv (γ : GName) : IProp GF :=
  iprop(∃ n : Nat, ghostVar γ (1 : Qp).half n)

theorem counter_alloc (N : Namespace) (E : CoPset) :
    ⊢ |={E}=> ∃ γ, inv N (counter_inv γ) ∗ ghostVar γ (1 : Qp).half (0 : Nat) := by
  imod ghostVar_alloc (0 : Nat) with ⟨%γ, Hv⟩
  icases ghostVar_split γ (0 : Nat) (1 : Qp).half (1 : Qp).half $$ [Hv] with ⟨Hv1, Hv2⟩
  · rw [Qp.half_add_half]; iexact Hv
  imod inv_alloc N E (counter_inv γ) $$ [Hv1] with #Hinv
  · inext; iexists 0; iexact Hv1
  imodintro
  iexists γ
  iframe # ∗

theorem counter_incr (N : Namespace) (γ : GName) (n : Nat) :
    inv N (counter_inv γ) ∗ ghostVar γ (1 : Qp).half n ⊢
      |={⊤}=> ghostVar γ (1 : Qp).half (n + 1) := by
  iintro ⟨#Hinv, Hv⟩
  iinv Hinv with ⟨%m, >Hv'⟩ Hclose
  icombine Hv Hv' gives % ⟨_, Heq⟩
  subst Heq
  imod ghostVar_update_halves (n + 1) γ n n $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv'] with _
  · inext; iexists _; iexact Hv'
  imodintro
  iexact Hv
```

Inside a WP: `wp_bind` the atomic instruction, `iinv`, `wp_apply_core` the
atomic spec, `iintro` its postcondition, `imodintro`, close the invariant
(`isplitl [..]` against the closing conjunct, as `wp_runtime_Semacquire` in
`sema.lean` does, or `imod Hclose $$ [..]`), and continue with `wp_auto`.

### Later credits

`wp_auto_lc n` (or `wp_apply (lc := n) ...`, `wp_pure_lc H`, `wp_call_lc H`) yields
`£ 1` hypotheses. Use them to strip a later from a non-timeless hypothesis under
a fancy update: `imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc1 Hi with Hi`
(`once.lean`), or `inext 1 credit: Hlc1` (iris-lean).

### Löb induction

`iloeb as IH generalizing %x H` (see `wp_Assume` in
`Perennial/Proof/github_com/goose_lang/primitive.lean` and the proof of
`wp_for` in `Loop.lean`).

### Time receipts

Time receipts (Mével, Jourdan, Pottier, "Time credits and time receipts in
Iris", ESOP 2019) let a proof assume that a program runs for fewer than `N`
steps, for a bound `N` that the proof does not fix, e.g. to show that a 64-bit
counter that is incremented once per call never overflows (given the premise
`N ≤ 2^64`). Files:
`Perennial/GooseLang/BoundedLang.lean` (semantics),
`Perennial/GooseLang/Receipts.lean` (ghost state and laws),
`Perennial/GooseLang/Lifting.lean` (`wp_GoInstruction_receipt`),
`Perennial/GooseLang/Adequacy.lean` (adequacy),
`Perennial/ProgramLogic/TimeReceiptsTest.lean` (laws and the paper's clock).

**The bound `N`.** `N` is the field `receiptBound GF : Nat` of the receipt
ghost state (with `receiptBound_pos : 0 < receiptBound GF`):

```
class ReceiptGS (GF : BundledGFunctors) where
  receiptTokName : GName
  receiptLbName : GName
  receiptBound : Nat
  receiptBound_pos : 0 < receiptBound
```

The receipts use only the generic ghost libraries. The step counter is a
`mono_nat` (`receiptLbName`), and `⧖ n` is its lower bound `n` plus `⌜n < N⌝`.
Each counted step `k` also issues an exclusive `ghost_map` token `k ↪ ()`
(`receiptTokName`), and `⧗ n` is `n` such tokens, each with `⧖ (k + 1)`.
Tokens are distinct steps, so the latest of `n` of them gives `⧖ n`; this is how
the snapshot rule and `⧗ n ⊢ ⌜n < N⌝` hold without the authoritative counter.
The receipts are ghost state of `GooseGlobalGS`'s `AllG GF` (`gooseAllG`, the
one `AllG` of every proof under `HeapGS`).

`ReceiptGS` is a field of `GooseGlobalGS`, hence available from `HeapGS`, so a
proof can write `receiptBound GF` without new section variables. Nothing else
depends on `N`: the language instance, `PureExec`/`Atomic` instances and the
ghost state to allocate (`GooseGpreS`) are the same for every `N`. A
proof that needs `N` to be small states it as a premise, e.g.
`(Hbound : receiptBound GF ≤ 2 ^ 64)`, and every caller passes the premise on;
the client discharges it when it picks `N` at adequacy time (below). Prefer to
put the premise only where it is needed: if the code is safe for every `N` and
only some resource of the postcondition depends on the bound, make that resource
conditional (a postcondition `⌜receiptBound GF ≤ 2 ^ 64⌝ -∗ R`) rather than
the whole spec.

**Semantics.** The trusted `BaseStep` is unchanged. The registered language
instance `goose_ectxi_lang` is a layer on top of it whose state is
`CfgState × Fuel`, with `Fuel = ⟨steps, threads⟩`; `steps` is a *fuel* for
*Go instruction* steps (`App (Val (GoInstruction op)) (Val v)`: function/method
resolution, typed loads, stores and allocations, struct operations, ...), and
`threads` the thread fuel of thread tokens (next section). With step fuel
`s + 1` a Go instruction takes its real step and leaves step fuel `s`; with
step fuel `0` it *stutters* (expression and state unchanged), the paper's
"`tick` diverges at the limit". All other steps (but `Fork` and `ThreadExit`,
which use the thread fuel) are real steps that leave the fuel alone. The
adequacy theorems start with step fuel `N - 1`, and the state interpretation
owns `receiptFuel s`, the authoritative receipt counter
`receiptAuth (N - (s + 1))`. Only Go instructions are counted because a step
that can stutter is neither pure (`PureExec`) nor atomic (`Language.Atomic`),
and the heap primitives must stay atomic for invariant opening; Go instructions
have a single lifting lemma (`wp_GoInstruction`) that handles the stutter by
Löb induction.

**Assertions and laws.** `⧗ n` (`receipt n`): `n` exclusive receipts; `⧖ n`
(`preceipt n`): persistent, "at least `n` counted steps happened". Below,
`N = receiptBound GF`.

| law | lemma |
|-----|-------|
| `⧗ (m + n) ⊣⊢ ⧗ m ∗ ⧗ n` | `receipt_add` |
| `⊢ \|==> ⧗ 0`, `⧗ n ⊢ ⧗ 0 ∗ ⧗ n` | `receipt_zero`, `receipt_zero_of` |
| `⧖ n` persistent, `⧖ (max m n) ⊣⊢ ⧖ m ∗ ⧖ n`, `⧖ n ⊢ ⧖ m` (`m ≤ n`), `⊢ \|==> ⧖ 0` | `preceipt_persistent`, `preceipt_max`, `preceipt_mono`, `preceipt_zero` |
| `⧗ n ⊢ \|==> (⧗ n ∗ ⧖ n)` (snapshot) | `receipt_snapshot` |
| `⧗ N ⊢ False`, `⧖ N ⊢ False` (hence `\|={E}=> False` for any `E`) | `receiptBound_elim`, `preceipt_bound_elim`, `receiptBound_fupd` |
| `⧗ n ⊢ ⌜n < N⌝`, `⧖ n ⊢ ⌜n < N⌝`, `⧗ 1 ∗ ⧗ n ⊢ ⌜n + 1 < N⌝ ∗ ⧗ (n + 1)` | `receipt_lt`, `preceipt_lt`, `receipt_add_one_lt` |

`⧗ N ⊢ False` holds without any invariant or mask (the paper needs
`TRInv` and its namespace): a receipt fragment records `N` and is only valid
below it.

**Getting receipts.** Every Go instruction step yields `⧗ 1` (and turns a
`⧖ m` into `⧖ (m + 1)`):

* `wp_GoInstruction_receipt` / `wp_GoInstruction_preceipt` (`Lifting.lean`),
  the general lifting lemmas;
* `wp_go_step_receipt K`, `wp_go_step_receipt'` (empty context),
  `wp_go_step_preceipt` (`PostLifting.lean`), for deterministic pure Go
  instructions (`⟦i, v⟧ ⤳ e`): `▷ (⧗ 1 -∗ £ 1 -∗ WP K[e] {{ Φ }}) ⊢ WP K[i v] {{ Φ }}`.
  Since `wp_auto` takes such steps silently, take the step by hand:
  `wp_bind (App (Val (GoInstruction (GoZeroVal _))) (Val _))`,
  `iapply wp_go_step_receipt'`, `inext`, `iintro Hr _`;
* `sync.atomic.wp_AddUint64_receipt`: `wp_AddUint64` for the unresolved call
  `atomic.AddUint64(addr, v)` as goose emits it; resolving the function is a
  Go instruction, and the atomic update receives its `⧗ 1`.

The heap primitives (`wp_load`, `wp_atomic_add`, `wp_cmpxchg_*`, ...) do not
produce receipts (they must stay atomic); every Go-level operation reaches them
through at least one Go instruction (a call or a typed access), whose receipt
can be used instead.

**Adequacy: picking `N` (and `T`).** `goose_adequacy` (and
`grove_ffi_single_node_adequacy`, `disk_adequacy`, `goose_invariance`) is
stated for the real semantics and every bound `N` (and every thread bound `T`,
next section): the WP premise `Hwp` is proved under the hypothesis
`receiptBound GF = N` (and `threadBound GF = T`, with the main thread's token),
and the conclusion is about executions of fewer than `N` steps (along which
fewer than `T` threads are live). The postcondition `φ` must exclude panics
(`hφ`, see "Panics"); the conclusion is that the main thread's final value
satisfies `φ`, that no thread is stuck, and that no thread has an unrecovered
panic:

```
theorem goose_adequacy [hPre : GooseGpreS GF] (N T : Nat)
    (e : Expr) (σ : state) (g : GlobalState) (φ : val → Prop) (hφ : ∀ p, ¬ φ (PanicV p))
    (Hinitg : extsInitgP g.globalWorld) (Hinit : extsInitP σ.world g.globalWorld)
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world -∗
        ownGoState σ.goState.packageState -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }})
    (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState)
    (Hsteps : RealNsteps n ([e], ((σ, g) : CfgState)) κs (t2, σ2))
    (Hbound : n < N) (Hthreads : σ.threads = 1)
    (Hlive : RealThreadsBelow T n ([e], ((σ, g) : CfgState))) :
    (∀ v t2', t2 = Val v :: t2' → φ v) ∧ (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧
      (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2)
```

A client chooses `N` and discharges the premises its proof makes about it from
`HN : receiptBound GF = N`. For a program that calls `wp_clock_incr`,
`N = 2^64` (or anything smaller) works (`TimeReceiptsTest.lean`):

```
  goose_adequacy (2 ^ 64) T e σ g φ hφ Hinitg Hinit
    (@fun hG HN _ Hlctx => Hwp (hG := hG) (Nat.le_of_eq HN) Hlctx) n κs t2 σ2 Hsteps Hn
    Hthreads Hlive
```

where `Hwp` is the client's WP proof under the premise `receiptBound GF ≤ 2 ^ 64`.
The result holds for executions of fewer than `2^64` steps. Since there is
nothing to gain from a smaller `N`, a client takes the largest `N` that all the
premises allow. `RealNsteps`/`RealNotStuck` are iris-lean's
`Language.NSteps`/`NotStuck` for `gooseRealEctxiLang`. The proof applies
iris-lean adequacy to the bounded language started with fuel `⟨N - 1, T - 2⟩`
(`goose_adequacy_blang N T hN hT`) and the simulation `bounded_nsteps_of_real`
(a real execution of at most `s` steps whose thread count stays below `T` is a
bounded one from fuel `⟨s, T - 1 - threads⟩`; no Go instruction and no `Fork`
stutters) and `realNotStuck_of_bounded` (every bounded step is backed by a
real one).

**Example.** `TimeReceiptsTest.lean` verifies the paper's clock
(`wp_clock_incr`, premise `receiptBound GF ≤ 2 ^ 64`): the invariant owns one
receipt per increment, and `receipt_add_one_lt` gives the bound on the counter
when the increment opens it.

### Thread tokens

Thread tokens let a proof assume that fewer than `T` threads are live at the
same time, for a bound `T` that the proof does not fix, e.g. to show that a
counter of pending goroutines (a `sync.WaitGroup`'s) never reaches `2^31`
(given the premise `T ≤ 2^31`): a thread token witnesses a live thread, and
`T` of them are contradictory. The device is that of time receipts, with
`Fork` in the role of the counted step and thread *exits* returning the fuel.
Files: `Perennial/GooseLang/Lang.lean` (`state.threads`, `ThreadExit`),
`Perennial/GooseLang/BoundedLang.lean` (thread fuel),
`Perennial/GooseLang/Threads.lean` (ghost state and laws),
`Perennial/GooseLang/Lifting.lean` (`wp_fork_tok`, `wp_ThreadExit`),
`Perennial/GooseLang/Adequacy.lean` (adequacy),
`Perennial/ProgramLogic/ThreadTokensTest.lean` (laws, a counter of live
threads that cannot overflow).

**The thread count in the semantics.** The real state counts the live threads:
`state.threads` is the main thread (counted for the whole execution)
plus the forked threads that have not exited. `Fork e` spawns the thread
`e ;; ThreadExit` and increments it; `ThreadExit`, a no-op that is the last
step of every forked thread, decrements it; no other step changes it
(an extension's step cannot, `extStep_threads`). A configuration with only the
main thread has `threads = 1`. This is the only change to the trusted
semantics; goose-generated code never contains `ThreadExit` itself.

**The bound `T`.** `T` is the field `threadBound GF : Nat` of the thread ghost
state (with `threadBound_gt : 1 < threadBound GF`, the main thread being live):

```
class ThreadGS (GF : BundledGFunctors) where
  threadTokName : GName
  threadBound : Nat
  threadBound_gt : 1 < threadBound
```

`ThreadGS` is a field of the per-generation `GooseLocalGS`, hence available from `HeapGS`, and
its tokens are ghost state of `GooseGlobalGS`'s `AllG GF` (`gooseAllG`, the
one `AllG` of every proof under `HeapGS`); as for `N`, a proof that needs `T` to be small states it as a premise
(`Hbound : threadBound GF ≤ 2 ^ 31`), discharged by the client at adequacy
time.

**The bounds as instances.** A premise on `T` (or on `N`) is restated by every spec between the
proof that uses it and the adequacy theorem that discharges it. `Perennial/ProgramLogic/Bounds.lean`
states it once instead: `ThreadBoundLe GF k` (`threadBound GF ≤ k`) and `ReceiptBoundLe GF k`
(`receiptBound GF ≤ k`) are `Prop`-valued classes. A development puts
`[ThreadBoundLe GF k] [ReceiptBoundLe GF k']` among its section variables; a proof that needs a
bound derives its form (`ThreadBoundLe.le`, `.le_of`, `.lt_of`), and the specs in between do not
mention it. The adequacy theorem gives the instances from its choice
(`ThreadBoundLe.of_eq`/`ReceiptBoundLe.of_eq` of `goose_adequacy`'s `threadBound GF = T`;
an example at the end of `ThreadTokensTest.lean`).

**Semantics.** The thread fuel `threads` of `Fuel` is the number of threads
that may still be forked. With thread fuel `t + 1` a `Fork` takes its real
step and leaves `t`; with thread fuel `0` it stutters (like a Go instruction
at step fuel `0`; `Fork` is therefore no longer `Atomic`, and `wp_fork_tok`
absorbs the stutter by Löb induction). A `ThreadExit` with thread fuel `t`
takes its real step and leaves `t + 1`. The adequacy theorems start with
thread fuel `T - 2`.

**Assertions and laws.** `threadToks n`: `n` exclusive thread tokens;
`threadTok = threadToks 1`. There are `T - 1` tokens in total. A token is one token
of each of `T` *levels* (`levelTok l`, below); a `ghost_map` holds the slots `0, ..., T - 2`
of every level, allocated by `thread_init` and never changed again (the token of slot `k` at
level `l` is `l * T + k ↪ ()` with `⌜k + 1 < T⌝`, so `n` tokens of a level are `n` distinct
slots and `n ≤ T - 1` without any authoritative part). One token is
the main thread's, handed to the program by the adequacy theorem; the others
are the thread fuel, owned by the state interpretation
(`threadFuel t = threadToks t`). Below, `T = threadBound GF`.

| law | lemma |
|-----|-------|
| `threadToks (m + n) ⊣⊢ threadToks m ∗ threadToks n` | `threadToks_add` |
| `⊢ threadToks 0` | `threadToks_zero` |
| `threadToks n ⊢ ⌜n < T⌝` | `threadToks_lt` |
| `threadToks T ⊢ False` (hence `\|={E}=> False`) | `threadBound_elim`, `threadBound_fupd` |
| `threadTok ∗ threadToks n ⊢ ⌜n + 1 < T⌝ ∗ threadToks (n + 1)` | `threadToks_add_one_lt` |

**Levels.** `levelToks l n`: `n` tokens of level `l` (`levelTok l = levelToks l 1`);
`threadToksFrom l n`: `n` tokens of each level from `l` to `T - 1`
(`threadTokFrom l = threadToksFrom l 1`, `threadToks n = threadToksFrom 0 n`). Each level has
its own `T - 1` tokens, and the levels of a whole token need not be of the same slot. A thread
can hand out some levels of its token and keep the others: a goroutine of a leveled join
(`sync.tokJoinL`, below) runs with `threadTokFrom 1`, its level `0` in the join, and can `Add` to
another such join or borrow from a pool at a level it holds (`threadPool.isThreadPoolL`). The
fuel and `ThreadExit` trade whole tokens, and `n` whole tokens contain `n` level-`0` tokens, so
whole tokens are fewer than `T` however they were assembled.

| law | lemma |
|-----|-------|
| `levelToks l (m + n) ⊣⊢ levelToks l m ∗ levelToks l n`, `⊢ levelToks l 0` | `levelToks_add`, `levelToks_zero` |
| `levelToks l n ⊢ ⌜n < T⌝`, `levelToks l T ⊢ False` | `levelToks_lt`, `levelBound_elim` |
| `levelTok l ∗ levelToks l n ⊢ ⌜n + 1 < T⌝ ∗ levelToks l (n + 1)` | `levelToks_add_one_lt` |
| `threadToksFrom l n ⊣⊢ levelToks l n ∗ threadToksFrom (l + 1) n` (`l < T`) | `threadToksFrom_succ`, `threadTokFrom_succ` |
| `threadToksFrom l n ⊣⊢ emp` (`T ≤ l`) | `threadToksFrom_of_le` |
| `threadTok ⊣⊢ levelTok 0 ∗ threadTokFrom 1` | `threadTok_level0` |
| `threadToks n ⊣⊢ [∗list] l ∈ List.range T, levelToks l n` | `threadToks_bigSepL`, `threadTok_bigSepL` |

**Getting and returning tokens.**

* `wp_fork_tok`: `▷ (threadTok -∗ WP e {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }} ∗ Φ #()) ⊢ WP (Fork e) {{ Φ }}`.
  The forking thread receives a token (out of the thread fuel), and the forked
  thread must end with one (its `ThreadExit` returns it to the fuel). Whether
  the token stays with the forking thread, goes to the forked thread, or is
  deposited in an invariant is up to the proof: every live thread is accounted
  for by exactly one token, wherever it is.
* `wp_fork`: the usual rule, `▷ WP e {{ v, ⌜v.isPanic = false⌝ }} -∗ ▷ Φ #() -∗ WP (Fork e) {{ Φ }}`;
  the forked thread keeps its token to itself.
* `wp_fork_tok_body`: `▷ (threadTok -∗ WP e {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }}) -∗ ▷ Φ #() -∗ WP (Fork e) {{ Φ }}`,
  the token given to the body (which uses it and ends with it);
  `wp_fork_tok_self`: `▷ WP e {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }} -∗ ▷ (threadTok -∗ Φ #()) -∗ WP (Fork e) {{ Φ }}`,
  the token kept by the forking thread, the body ending with one from elsewhere (its `Done`).
* `wp_fork_tok_upd`: `▷ (threadTok -∗ £ 1 -∗ |={E}=> (WP e {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }} ∗ Φ #())) ⊢ WP (Fork e) @ E {{ Φ }}`,
  `wp_fork_tok` with a ghost update at the fork step. `Fork` may stutter, so it
  is not atomic and no invariant can be opened around a `go` statement; this
  is how a proof exchanges resources with an invariant exactly at the fork
  (`wp_fork_tok` is derived from it).
* `wp_ThreadExit`: `threadTok -∗ ▷ Φ #() -∗ WP ThreadExit {{ Φ }}` (used by
  `wp_fork_tok`; goose-generated code does not contain `ThreadExit`).

**The `WaitGroup` argument.** `WaitGroup.wp_Add` asks its caller to bound the
new counter by `2^31` (Go's `Add` panics past it). A loop that `Add(1)`s and
spawns a goroutine with a deferred `Done` per iteration cannot bound its counter
by induction: the scheduler may delay every `Done`. With thread tokens, the
thread that calls `Add(1)` deposits its own token in the wait group's invariant
and receives a fresh one at the `go` statement (`wp_fork_tok_self`); the
goroutine takes the deposited token back at its `Done` and exits with it. The
invariant then owns one token per pending `Done`, so `threadToks_add_one_lt`
bounds the counter by `T` when `Add` opens it, and `T ≤ 2^31` keeps the 32-bit
counter from overflowing: the informal argument that `2^31` goroutines cannot be
live at once, made in the logic. `ThreadTokensTest.lean` (`wp_counter_register`)
is this argument for a counter of live threads in miniature; etcd-grove's cache
(`cacheWgInv`) uses it for `sync.WaitGroup` itself. `sync.tokJoin`
(`Perennial/Proof/sync/WaitGroupTokJoin.lean`) packages it as a join idiom:
`WaitGroupJoin`'s `Add`/`Done`/`Wait` with the counter backed by thread tokens
instead of a bound on the `Add`s, and a slot's token lendable to another
thread-token-backed structure (`lend_acc`, `unlend_acc`) under a client's
lending law.
`sync.tokJoinL` (`Perennial/Proof/sync/WaitGroupTokJoinL.lean`) is the leveled variant: a
group with pending level `p` takes a level-`p` token at `Add` (pending), swaps in the fresh
token's level `0` at the `go` statement (`tokJoinL.wp_fork`, `start`) and gives the pending token
back, so the goroutine runs with `threadTokFrom 1` and `Done` returns its level `0`; the counter
is below `2 * T` (premise `2 * threadBound GF ≤ 2 ^ 31`).

**Adequacy: picking `T`.** `goose_adequacy N T` (above) assumes `σ.threads = 1`
of the initial configuration and `RealThreadsBelow T n ([e], (σ, g))`: every
configuration reachable in at most `n` real steps has `threads < T`. The WP
premise may assume `threadBound GF = T` and receives `threadTok`. A client
that assumed `threadBound GF ≤ 2 ^ 31` takes `T = 2 ^ 31`
(`ThreadTokensTest.lean`); as for `N`, there is nothing to gain from a smaller
`T`.

**Adequacy: the thread bound along the execution.** `RealThreadsBelow T n` is about
every execution of at most `n` steps, not the one the theorem concludes about. For a
program whose goroutine count an adversarial schedule can grow without limit (a ticker
goroutine that keeps firing while the goroutines it spawns are never scheduled), the only
way to discharge it is `T = n + 2` (`real_nsteps_threads`: each step forks at most one
thread), which then bounds the step count by whatever constant the proof needs
(`threadBound GF ≤ 2 ^ 31` gives `n + 2 ≤ 2 ^ 31`). `goose_adequacy_below`
(`GooseLang/AdequacyAlong.lean`) takes the bound on the execution itself instead:

```lean
inductive RealNstepsBelow (T : Nat) :
    Nat → List Expr × CfgState → List Observation → List Expr × CfgState → Prop
  | refl (ρ) : ρ.2.1.threads < T → RealNstepsBelow T 0 ρ [] ρ
  | cons : ρ₁.2.1.threads < T → Language.Step ρ₁ κ ρ₂ →
      RealNstepsBelow T n ρ₂ κs ρ₃ → RealNstepsBelow T (n + 1) ρ₁ (κ ++ κs) ρ₃

theorem goose_adequacy_below [hPre : GooseGpreS GF] (N T : Nat) (e σ g φ hφ Hinitg Hinit)
    (Hwp : ...)  -- as goose_adequacy's
    (n κs t2 σ2) (Hsteps : RealNstepsBelow T n ([e], (σ, g)) κs (t2, σ2))
    (Hbound : n < N) (Hthreads : σ.threads = 1) : ...  -- goose_adequacy's conclusions
```

so the client takes `T = 2 ^ 31` and `N` from the receipts alone; the executions the
theorem leaves out are exactly those in which `T` threads are live at once. The proof is
`goose_adequacy`'s: the simulation into the bounded layer (`bounded_nsteps_of_real_below`)
only ever used the thread bound along the given execution. `RealNstepsBelow.of_threadsBelow`
gives the new hypothesis from the old one (so `goose_adequacy` follows,
`goose_adequacy_of_below`), `.of_one` gives it at `T = n + 2` from one thread, `.mono`
raises `T`, `.nsteps` forgets it. `goose_invariance_below` is the same for
`goose_invariance`.

With crashes (same file): `RealCrashNstepsBelow boot T n ρ κs ρ' b` is `RealCrashNsteps`
whose every generation is a `RealNstepsBelow T` (the restarted configuration `[boot]` is
the first of the next generation, so it is bounded too), and `goose_crash_adequacy_below`
is `goose_crash_adequacy` with `Hsteps : RealCrashNstepsBelow e T n ([e], (σ, g)) κs
(t2, σ2) b` in place of `Hsteps`/`Hlive`; the same `of_threadsBelow`, `of_single`, `mono`,
`nsteps`, and the check `goose_crash_adequacy_of_below`. The distributed forms are below.

### Initial states of extensions

Files: `Perennial/GooseLang/Lang.lean` (`ExtSemantics.initLocal`/`initGlobal`,
`extsInitLocal`/`extsInitGlobal`), `GooseLang/Lifting.lean` (`ExtInitCompat`),
`GooseLang/InitAdequacy.lean` (`goose_adequacy_init` and the others), and the
example `Perennial/ProgramLogic/ExtInitTest.lean`.

The states an execution starts from belong to the trusted semantics: each
extension's `ExtSemantics` has `initLocal s g` (a state `s` of the extension on a
machine before its process has taken a step, for the global state `g`) and
`initGlobal g`, both `True` by default (no assumption, the strongest theorem). For
the program, `extsInitLocal σ g` and `extsInitGlobal g` are their conjunctions over
the extensions. A top-level theorem assumes these, never the ghost state's
`ExtInterp.initP`/`initgP`, which are chosen with the proof (an interpretation
with `initP := False` would make a theorem stated with it vacuous).

A value other than the default is trusted: either an assumption that every real start
of a machine satisfies (`ExtInitTest`'s resource is not yet taken), or a constraint on
state only the model has (sha256's `initGlobal`: nothing hashed yet, where the global
state records the run's hashed inputs). The extension's docstring says which. The two
predicates must be jointly satisfiable, or every `_init` theorem is vacuous: an
extension that sets either proves `∃ g s, initGlobal g ∧ initLocal s g` next to its
`ExtSemantics` instance (an `example`: sha256's in `Ext/Sha256/Impl.lean`, `onceExt`'s
in the example file). The extensions' states are independent, so these witnesses
together satisfy the program's `extsInitGlobal`/`extsInitLocal`.

A top-level statement names its tuple of semantics explicitly, as the example's
`onceSemantics` (`@[reducible] def`, made a local instance, with the theorem stated
over the closed list), rather than leaving `[GooseSemantics]` or an extension's
`ExtSemantics` to instance resolution at the use site: `extsInitLocal` and
`extsInitGlobal` unfold through whatever instance is found, so a second
`ExtSemantics E` instance in scope (one with a stronger `initLocal`, say) could
otherwise silently change what the theorem assumes.

The adequacy theorems still allocate the ghost state under `extsInitP`/`extsInitgP`;
their `_init` versions (`goose_adequacy_init`, `goose_crash_adequacy_init`,
`goose_dist_adequacy_init`, `goose_dist_crash_adequacy_init`,
`goose_dist_mixed_crash_adequacy_init`) take the trusted
predicates and `GooseInitCompat`: every extension's interpretation accepts its
semantics' initial states (`ExtInitCompat E`, an instance next to the
`ExtInterp`). For a closed list it is `⟨inferInstance, ..., trivial⟩`.

The initial states constrain only the first start of a machine; a restart is in
whatever state `crash` gives. When a restarted machine is meant to start afresh
(a volatile state), `crash` should produce only initial states:
`ExtSemantics.CrashRestartsInit E` (`Lifting.lean`, outside the trusted semantics),
which an extension may prove as a check and no theorem requires (a durable state does
not have it).

### Crashes

Files: `Perennial/GooseLang/Lang.lean` (`Crash`, `ExtSemantics.crash`),
`GooseLang/CrashLang.lean` (`RealCrashNsteps`), `GooseLang/CrashAdequacy.lean`
(`goose_crash_adequacy`), `GooseLang/Ext/Fs/Adequacy.lean` (`fs_crash_adequacy`),
and the example `Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/crashfs/`.

A crash kills every thread of the node and restarts it with a boot program;
`Crash σ σ'` gives the restart's local state: any heap, the same Go context,
no package initialized, one thread, and each extension's local state crashed
by its `ExtSemantics.crash`. The global state is kept. There is no crash WP:
each generation (the run between two crashes) is proved with the standard WP,
under the shared `GooseGlobalGS` and its own `GooseLocalGS` (heap, package
state, extensions' local ghost state, thread tokens, and the crash token:
the state interpretation owns `notCrashed`, which the adequacy proof turns
into the persistent `crashed` at the crash).

`goose_crash_adequacy N T e σ g φ ... P Hstart Hwp` is about executions with
crashes of the boot program `e` (`RealCrashNsteps e`) of fewer than `N`
steps in all along which fewer than `T` threads are live
(`RealCrashThreadsBelow e T`), from a state with one thread. Its hypotheses
on the proof:

* `P : ∀ [GooseGlobalGS .hasLC GF], GooseLocalGS GF → IProp GF`, the boot
  program's precondition, over a generation's local ghost state;
* `Hstart`: `P` of the first generation, from the extensions' start resources
  and the initial package state;
* `Hwp`: in every generation, the WP of `e` from `P` and the main thread's
  token, together with `P L'` of whatever next local ghost state `L'` the
  crash allocates, from the generation's `crashed`, the extensions'
  `crashStart` resources, `L'`'s empty package state and a later credit `£ 1`.
  Since a thread's resources are lost at a crash, what `P L'` needs must live
  in invariants; the credit strips the later off what the crash obligation
  takes out of one (`lc_fupd_elim_later`). Shape: `P L -∗ threadTok ={⊤}=∗
  WP e {{ φ }} ∗ ∀ L', crashed -∗ extsCrashStart L L' -∗ ownGoState ∅ -∗ £ 1
  ={⊤}=∗ P L'`; a proof that does not need the credit ignores it with `_`.
  Example: `Perennial/ProgramLogic/GenStartTest.lean`.

Each extension provides `ExtCrashInterp` (how its ghost state survives a
crash); the filesystem keeps its ghost state (`crashStart old new := ⌜new = old⌝`).
There is no separate recovery procedure: a crash restarts the boot program.
As for `goose_adequacy`, the bounds are no restriction for a
client: an execution of `n` steps from one thread has fewer than `n + 2` live
threads (`RealCrashThreadsBelow.of_single`), and `fsGF` (with `fsGpreS`)
provides the ghost state of a filesystem program, so the example's
`crash_safety` mentions neither.

#### Crash-shared state and the crash token

Files: `Perennial/GooseLang/NotCrashed.lean`, `GooseLang/CrashToken.lean`; example
`Perennial/ProgramLogic/NotCrashedChanTest.lean`.

State that a generation shares with the generations after its crash lives in an
invariant of the form `inv N (P ∨ crashed ∗ tok)`: `P` while the generation runs, and
after its crash `crashed ∗ tok`, which the crash obligation of `Hwp` (holding the
exclusive `tok`) swaps in to take `P` for the next generation (`token γ`,
`Ghost/Token.lean`, is a ready `tok`). A thread of the running generation must rule
out the crash side to use `P` at all, to update it and also to read it (a later
generation may have changed it): that takes the generation's `notCrashed`. No thread
owns it: the state interpretation does (`gooseBstateInterp`), so a thread holds it
only at a step. So a ghost step on crash-shared state needs one of:

* `ncfupd E1 E2 P`, notation `|NC={E1,E2}=> P` (`|NC={E}=> P`): the crash-token
  update, `notCrashed -∗ |={E1,E2}=> notCrashed ∗ P`. A plain update is one
  (`ncfupd_of_fupd`); `ncfupd_trans`, `ncfupd_wand`, `ncfupd_bind`,
  `ncfupd_fupd_l`/`_r` compose them. It is reducible: open one with
  `imod H $$ Hnc with ⟨Hnc, H⟩`.
* `inv_nc_acc Hsub : inv N (P ∨ crashed ∗ Q) ⊢ |NC={E, E ∖ N}=> ▷ P ∗ (▷ P ={E ∖ N, E}=∗ True)`:
  open such an invariant on its live side (`notCrashed_or_crashed`, `ncfupd_or_crashed`:
  the same without an invariant).
* `wp_ncfupd e Φ h : (|NC={E}=> WP e {{ Φ }}) ⊢ WP e {{ Φ }}` for a non-value `e`
  (`h : toVal e = none`, usually `rfl`): an update before a step (in a proof,
  `iapply wp_ncfupd _ _ rfl` and `iintro Hnc` in place of `iapply fupd_wp`). Also
  `wp_notCrashed_acc` (the same, unfolded).
* `wp_atomic_nc`: `wp_atomic` whose mask-changing update before the atomic step is a
  crash-token update (the client's update of a logically atomic spec around an atomic
  step).
* `wp_ncfupd_post e Φ h : WP e {{ v, |NC={E}=> Φ v }} ⊢ WP e {{ Φ }}`: an update in the
  postcondition of a non-value `e`, run after its last step (a ghost step at a function's
  return).

The channel specifications' atomic updates (`sendAu`, `recvAu`, `sendNestedAu`,
`recvNestedAu`, `closeAu`, the nonblocking and `Alt` ones, `bufferedSendAu`,
`Golang/Theory/Chan/AuSpec/ChanAuBase.lean`) are crash-token updates:
`|NC={⊤,∅}=> ▷ ∃ s, ownChan γ V s ∗ …`. The channel code runs the client's update at
its linearization point (`wp_ncfupd`, in `ChanAuSend.lean`/`ChanAuRecv.lean`), so the
update may open a crash-shared invariant: a ghost step on crash-shared state
linearized with a send, a receive or a close (also in a `select` clause, whose
precondition is such an update, and in the channel idioms). To prove one of them,
`unfold sendAu`, then either `iintro Hnc` (to use the token: `inv_nc_acc ... $$ Hinv`,
then `imod H $$ Hnc with ⟨Hnc, HP, Hclose⟩`, and give `Hnc` back after the mask-changing
update to `∅`) or `iapply ncfupd_of_fupd` (without it, as before). The example
`NotCrashedChanTest` is a goroutine whose `select { case ch <- 1: ; case <-done: }`
increments a counter kept in a crash invariant exactly when the send fires, proved up to
`goose_crash_adequacy` (`crash_safety`).

### Distributed systems

Files: `Perennial/GooseLang/DistLang.lean` (`DistCfg`, `DistStep`,
`DistNsteps`, `distInit`, `DistThreadsBelow`), `GooseLang/DistAdequacy.lean`
(`goose_dist_adequacy`, `nodeWp`; with crashes `goose_dist_crash_adequacy`,
`nodeStart`), `GooseLang/Ext/Net` (the toy network
`netExt`), `GooseLang/Ext/Net/Adequacy.lean` (the closed list `[fsExt, netExt]`,
`fsNetGF`), and the example
`Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/netfs/`.

A distributed system is a list of nodes, each with its own thread pool and
local `state` (heap, Go runtime, the extensions' local states), sharing one
`GlobalState` (the extensions' global states, e.g. the network). A step is a
real thread-pool step of one node, on its local state and the global state;
forked threads join that node. There is no distributed WP: each node's program
is proved with the standard WP, under the shared `GooseGlobalGS` and its own
`GooseLocalGS`.

`goose_dist_adequacy N T es g φ ... Hwp` is about executions of the system
`distInit es g` (node `i` runs `es[i].1` from `es[i].2`) of fewer than `N` steps
in all along which every node has fewer than `T` live threads. Its hypothesis
`Hwp`: for every global ghost state with receipt bound `N`, from the
extensions' global start resources (e.g. the network's points-to),
`|={⊤}=> [∗list] i ↦ n ∈ es, nodeWp T n.1 n.2 (φ i)`. The fancy update is the
global setup, where the client allocates the invariants the nodes share (a
protocol over the network); `nodeWp T e σ φ` is, for every local ghost state
`L` of the node (thread bound `T`, the node's Go context), the WP of `e` with
postcondition `φ` from the node's start resources (the extensions' local start
resources, the package state, the main thread's token), as `Hwp` of
`goose_adequacy`. Under `nodeWp`, the client builds `hG : HeapGS := ⟨G, L⟩`
for its specs; to use specs that assume a fixed `GoLocalContext`, destructure
`L` and substitute its Go context (the example's `Results.lean`). The
conclusion is, for every node, that of `goose_adequacy`. Time receipts count
the steps of all nodes together; thread tokens are per node. With
`DistThreadsBelow.of_single` and `fsNetGF`, a client's theorem mentions no
bound and no ghost state.

With crashes: `DistCrashNsteps boots` adds a crash step, which replaces node
`i`'s thread pool by `[boots[i]]` and its local state by a `Crash`ed one, and
keeps the global state. The boot programs are the nodes' programs
(`es.map Prod.fst`): a node has a single boot program, run at the start and
after every crash. `goose_dist_crash_adequacy N T es g φ ... P Hstart Hwp` is
`goose_crash_adequacy` per node: `P : ∀ [GooseGlobalGS .hasLC GF], Nat →
GooseLocalGS GF → IProp GF` is the precondition of node `i`'s boot program in
a generation `L`; `Hstart` is the global setup followed by every node's first
`P i` (`nodeStart`, from the node's start resources); `Hwp` is, for every
generation of every node, the WP of its boot program from `P i` and the main
thread's token, together with `P i L'` of the next generation, from `crashed`,
`extsCrashStart`, the empty package state and a later credit, as for
`goose_crash_adequacy`. What `P i L'` needs from the old
generation must be persistent (invariants, discarded points-to) or come back
through `extsCrashStart` (`fsNet_crashStart`: a crash keeps the files' and the
address's ghost state). The bounds are as without crashes
(`DistCrashThreadsBelow.of_single`); a crash counts as a step.

Some nodes crashing, others not: `goose_dist_mixed_crash_adequacy N T crashing
stable g φ ... P Hstart Hwp` is about the system `crashing ++ stable` with the
boot programs `crashing.map Prod.fst` (`DistCrashNsteps` crashes only the nodes
that have a boot program, so the stable nodes never crash). `Hwp` and `P` are as
above, for the crashing nodes only; `Hstart` gives, after the global setup, every
crashing node's first `P i` and every stable node's `nodeWp` (node
`crashing.length + j` for `stable[j]`), as in `goose_dist_adequacy`: a stable
node keeps what it owns for the whole execution, with nothing to re-establish
after a crash. `goose_dist_crash_adequacy` is its case `stable = []`. Example:
`Perennial/ProgramLogic/MixedCrashTest.lean`, which also shows that the
stable node's obligation could not be met if it crashed.

The thread bound along one distributed execution: `DistCrashNstepsBelow boots T n
c κs c'` is `DistCrashNsteps boots n c κs c'` with every configuration, the first
and the last included, having fewer than `T` live threads on every node
(`DistCfgThreadsBelow`); it is `RealNstepsBelow` for several nodes, with crashes.
A statement whose thread bound is a premise about the execution it is about (a
robustness statement: "fewer than `T` goroutines alive at once on any machine")
quantifies over these, and its step bound need not be below its thread bound.
`goose_dist_crash_adequacy_below` and `goose_dist_mixed_crash_adequacy_below`
(`DistAdequacy.lean`) are the crash adequacy theorems over it, with no `Hlive`
(`Hsteps : DistCrashNstepsBelow (es.map Prod.fst) T n (distInit es g) κs c`; the mixed
one's `DistCrashNstepsBelow (crashing.map Prod.fst) T n (distInit (crashing ++ stable) g)
κs c`), and `goose_dist_adequacy_below` the one without crashes, over
`DistCrashNstepsBelow []` (with no boot programs, no node crashes;
`DistCrashNstepsBelow.of_distThreadsBelow` gives it from `goose_dist_adequacy`'s premises). Their proofs are the old ones with the simulations `bdist_crash_nsteps_of_real_below`
/ `bdist_nsteps_of_real_below` (`DistLang.lean`), which read the thread bound off the
execution; each old theorem follows (`goose_dist_*_of_below`). `of_threadsBelow` turns the
old premise into the new one, `of_single` gives `n + 2` from one thread per node, `nsteps`
forgets it, and `mono` raises `T`.

The network (`netExt`): a node's local state is its address; the network maps
each address to the set of messages sent to it, each with its sender's address.
`wp_NetSend_atomic` adds `⟨netAddr, data⟩` to the messages of `to`
(`to n↦ ms`), and `wp_NetRecv_atomic` returns some message of `netAddr n↦{q} ms`;
a receive may also wait (stutter) forever, and a message may be delivered any
number of times. Both are logically atomic, for a protocol invariant that owns
the network's points-to (the example's `netInv`).

### Package initialization

```lean
-- The two instances every package proof defines (here as `example`s, since
-- `Perennial/Proof/sync/Base.lean` already declares them for `sync`):
example : IsPkgInit (IProp GF) pkg_id.sync := define_is_pkg_init iprop(True)
example : GetIsPkgInitWf (IProp GF) pkg_id.sync := build_get_is_pkg_init_wf

-- The initialization proof: run `package.init`, initialize the imported
-- packages in order, and conclude `isPkgInit`.
example (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.sync get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.sync }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply internal.synctest.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hsynctest⟩
  wp_apply internal.race.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hrace⟩
  wp_apply sync.atomic.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hatomic⟩
  iframe Hown
  is_pkg_init_finish
```

Initialized packages stay initialized. `ownGoState σ` (inside `ownInitializing g`)
holds a ghost map of `σ`'s initialized packages that only grows; its persistent
fragment `ownGoStateLb σ0` says the packages `σ0` has initialized are
initialized (`ownGoStateLb_le`). `ownInitializingLb g σ0` (`⊣⊢ ownInitializing g ∗
ownGoStateLb σ0`, `ownInitializingLb_iff`) is kept by every proof that keeps
`ownInitializing g`: `wp_ownInitializingLb` for a WP, `initLb_of_initSpec` for an
initializer meeting the standard spec above. So a package's `wp_initialize'` need
not be restated to show that it initializes nothing away. The price is that
`wp_PackageInitStart` takes the premise that the package is not initialized (an
autoParam `by assumption`: `package.init` checks first).

**A fact that takes a parameter.** A package whose fact names something the
program's proof chooses (per-run ghost state its initializer fills, allocated by
the proof before the program starts) declares a family of facts instead of one:
`IsPkgInitParam PROP pkg`, with `Param : Type` and `inst : Param → IsPkgInit PROP
pkg`. Code proved at a known parameter uses the fact there (`IsPkgInitParam.inst x`,
usually through a local instance taking the parameter's class as an argument). An
importer's fact holds `isPkgInitSome pkg` (`∃ x, isPkgInit (inst x) pkg`, persistent):
`define_is_pkg_init` writes it for every dependency with an `IsPkgInitParam`
instance, so the importer's `IsPkgInit` instance takes no parameter. Its
`GetIsPkgInitWf` instance does (give it an explicit binder, `instance [MyGS] :
GetIsPkgInitWf …`, not a section variable): the well-formedness fixes the fact the
package's initializer establishes, at the parameter the importer's initializer
relies on. `is_pkg_init_finish` proves an `isPkgInitSome` conjunct from the fact at
a parameter (the `Frame` instance `isPkgInitSome_frame`), and `solve_pkg_init`
proves `isPkgInitSome` goals and searches through `isPkgInitSome` hypotheses (for
facts that do not depend on the parameter). Worked example:
`Perennial/Golang/Theory/PkgParamTest.lean`.
