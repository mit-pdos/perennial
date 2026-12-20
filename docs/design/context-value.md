# Design: `Context.Value` at keys other than `&cancelCtxKey`

- **Date:** 2026-11-08. **Status:** approved in principle (etcd-grove-81, 2026-11-08); **implemented** on
  this branch, with the changes listed in §7.
- **Branch:** `ctx-value`, off `lean` at `84d538063`.
- **Requested by:** etcd-grove, for two needs that are one family:
  - **B2-F1** (sweep repairs 1). `ctx.Value(StartTimeKey{})` and `ctx.Value(keepAliveCtxKey{})` for
    `s.ctx = WithCancel(Background())` and for contexts derived from it by `WithValue`. These replace
    two axioms that claim the result for every `isContext`. That claim is false: an `isContext` may
    hold any value under the key, and a user `Context` may panic in `Value`.
  - **P-RL1** (k8s stage 7f). For `child = WithCancel(parent)` and a key `k ≠ &cancelCtxKey`, the
    child's `Value(k)` is the parent's. That stage's parent is a `*valueCtx` chain (grpc metadata).
- **Kind:** proofs over the translated `context` package. There is no new axiom, no new trusted
  code, and no change to an existing statement except stronger posts.

## 1. What is missing

At `lean`, `context`'s specs give `Value` only at `&cancelCtxKey`:
- `isContext`'s `"#HValue"` (`Proof/context/Base.lean:583`, and `:609`: "the `Values` field of
  `ContextDesc` is unused");
- `context.cancelCtx.Value.spec`.

Nothing says what `Value(k)` returns at any other key, for any context. There is also no spec of
`backgroundCtx`'s `Value`. `withCancel`'s post already makes the new context's parent field
read-only (`ctxField c ↦□ parent`, `Spec/context/withCancel_.lean:38`). `wp_WithCancel_gen` then
folds it into `isContext`, and `WithCancel`'s public posts drop it. So a client cannot follow
`cancelCtx.Value`'s `value(c.Context, key)`.

## 2. Go (go1.27.3, `src/context/context.go`)

```go
func (c *cancelCtx) Value(key any) any {
	if key == &cancelCtxKey { return c }
	return value(c.Context, key)
}
func (c *valueCtx) Value(key any) any {
	if c.key == key { return c.val }
	return value(c.Context, key)
}
func (emptyCtx) Value(key any) any { return nil }   // backgroundCtx, todoCtx embed it
func value(c Context, key any) any {
	for {
		switch ctx := c.(type) {
		case *valueCtx:   if key == ctx.key { return ctx.val }; c = ctx.Context
		case *cancelCtx:  if key == &cancelCtxKey { return c }; c = ctx.Context
		case withoutCancelCtx: if key == &cancelCtxKey { return nil }; c = ctx.c
		case *timerCtx:   if key == &cancelCtxKey { return &ctx.cancelCtx }; c = ctx.Context
		case backgroundCtx, todoCtx: return nil
		default:          return c.Value(key)
		}
	}
}
```

`value(c, k)` is `c.Value(k)` with the loop unrolled. It reads the fields of the standard types
directly instead of calling their `Value` methods. So a law stated only with `parent.Value(k)` is
not enough for the child: P-RL1's first wording was false for exactly this reason (the 7f review).
The laws below carry both `x.Value(k)` and `value(x, k)` for every context `x` they describe.

## 3. The proposal

### 3.1 One predicate

```lean
/-- `ctxValue x k R` (persistent, sealed): `x.Value(k)` returns, with a result satisfying `R`, and
so does `context.value(x, k)` (from any loop state at `x`). -/
@[no_expose] def ctxValue (x : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) : IProp GF
instance ctxValue_persistent ...
theorem ctxValue_Value : ctxValue x k R ⊢
  {{ True }} (App (Val #(methods x.ty go!"Value" x.v)) (Val #k)) {{ (v : GoInterface), RET #v; ⌜R v⌝ }}
theorem ctxValue_mono : (∀ v, R v → R' v) → ctxValue x k R ⊢ ctxValue x k R'
```

Internally it is `□ (WP x.Value(k) {R} ∧ ∀ lc lk lres, the loop of value from c ↦ x … {R})`. The
loop form is internal: it lets the `*cancelCtx` and `*valueCtx` cases continue the caller's loop
instead of calling `value` again.

### 3.2 The laws (all proved over `Code/context.lean`)

- **L1, the roots.** `⊢ ctxValue backgroundCtxVal k (· = interface.nil)`, and the same for
  `todoCtxVal`, for every `k`. This is the `case backgroundCtx, todoCtx` branch and `emptyCtx.Value`.
  See §5 on how the translation handles `todoCtx` here.
- **L2, `*cancelCtx` (B2-F1, and P-RL1 for every parent this file describes).**
  `ctxField c ↦□ parent ∗ ⌜k ≠ cancelCtxKeyAny⌝ ∗ ctxValue parent k R ⊢
  ctxValue (interface.mk (ptr cancelCtx.ty) #c) k R`. There is no premise on the parent's type: the
  parent enters through its own `ctxValue`, not through `parent.Value`. This is what makes P-RL1
  true.
- **L3, `*timerCtx`.** The same, through the embedded `cancelCtx`'s `Context` field (`tcc c`, which
  `timerCtx.cancel.spec` already reads read-only). The `Value` method is the promoted
  `(*cancelCtx).Value`.
- **L4, `*valueCtx`** (for `WithValue`, translated with its body over the model of
  `reflectlite`'s `rtype.Comparable`; `WithValue.spec` gives the three fields `↦□` for a non-nil
  parent and a non-nil key of a comparable type, `comparableN`). The law is stated over its
  fields, so that whatever produces a `valueCtx` only states the fields:
  `valueCtxFields p parent key val ∗ ⌜safe to compare k with key⌝ ∗ ⌜k = key → R val⌝ ∗
  (⌜k ≠ key⌝ -∗ ctxValue parent k R) ⊢ ctxValue (interface.mk (ptr valueCtx.ty) #p) k R`.
  - `valueCtxFields` is the three fields read-only, plus `key`'s comparability (`WithValue` panics
    on a non-comparable key).
  - "Safe to compare" means `k`'s dynamic type is not `key`'s, or is comparable. `key == ctx.key`
    on two `any`s panics only if both dynamic types are the same non-comparable type. The
    comparisons with `&cancelCtxKey` (a `*int`) never panic.
- **L5, other contexts.** `⌜x.ty` is none of `ptr valueCtx`, `ptr cancelCtx`, `withoutCancelCtx`,
  `ptr timerCtx`, `backgroundCtx`, `todoCtx⌝ ∗ □ {{ True }} x.Value(k) {{ v, ⌜R v⌝ }} ⊢
  ctxValue x k R`. This is the `default` branch: an application's own context type, whose `Value`
  spec its owner gives.

### 3.3 The constructors' posts (stronger, nothing else changes)

- `WithCancel.spec` and `wp_WithCancel_any`: the post also gives
  `□ ∀ k R, ⌜k ≠ cancelCtxKeyAny⌝ -∗ ctxValue parent k R -∗ ctxValue ctx' k R`. This is L2 with
  `withCancel`'s `ctxField c ↦□ parent`, which the proof already has (`Hf`).
- `wp_WithCancel_Background`: `□ ∀ k, ⌜k ≠ cancelCtxKeyAny⌝ -∗ ctxValue ctx' k (· = nil)`, by L1
  and L2.
- `WithDeadline`/`WithTimeout`/`WithDeadlineCause`, and their `Background` forms: the same, by L3.
- `isContext` and `ContextDesc` are unchanged. Folding `ctxValue` into `isContext` (for the
  `Values` field) would change every client of `isContext`. It is left as a later option, recorded
  here.

### 3.4 What it serves

- **B2-F1.** `s.ctx = WithCancel(Background())` gets `ctxValue s.ctx k nil` at every key that is
  not `&cancelCtxKey`. Through `ctxValue_Value`, that is the `{{True}} s.ctx.Value(k)` that
  etcd-grove's `WithValue` wand takes. `startTimeOk`/`keepAliveOk` follow, and the two axioms
  `context.ValueStartTime`/`ValueKeepAlive` are deleted. The client's local `WithCancelBackground`
  spec is a corollary.
- **P-RL1.** `child = WithCancel(parent)` with `ctxValue parent k R` gives `ctxValue child k R`,
  for any parent type. For 7f's parent (a `*valueCtx` from `WithValue`, through
  `metadata.AppendToOutgoingContext`), the client's `WithValue` spec states `valueCtxFields` and
  L4 gives `ctxValue`. That is a change in etcd-grove's trust-boundary spec, not in Perennial.
- **Not covered: P-RL2** (derivations over a parent whose `Err` is any error after `Done`). It is
  another family: `isContext` generalized over its errors' predicate. It stays a separate proposal.

## 4. Cost and risk

- About 300-500 lines in `Perennial/Proof/context/` (a new `Value.lean`; posts in
  `WithCancelGen.lean`, `Results.lean`, `TimerCtx.lean`, `WithDeadline*.lean`).
- The loop proof is the bulk: a `for` with five type assertions per iteration, proved once with
  an invariant over the current `c`.
- Trusted base: unchanged. No assumption, no axiom, no trusted code. `etc/trusted-delta.py` should
  print nothing.

## 5. A translator bug found on the way (separate fix, `fix-semantics`)

goose translates a type-switch case that lists several types incorrectly: it tests the first type
twice and never tests the last one.

- In `goose.go` (`typeSwitchStmt`), `for i := range c.List[1:] { cond = ... getCond(i) ... }`
  iterates `i = 0 .. n-2`, so it should be `getCond(i+1)`.
- Gold evidence:
  - `testdata/examples/unittest/type_switch.go`'s `multiTypeSwitch` (`case int, string:`)
    translates to `If (Snd (TypeAssert2 go.int $y)) true (Snd (TypeAssert2 go.int $y))`
    (`Code/.../unittest.lean:5701`): a `string` takes the other branch.
  - `context.value`'s `case backgroundCtx, todoCtx:` translates to `backgroundCtx` twice
    (`Code/context.lean:1777`).

The model then differs from Go: the case's body is skipped for the last type. That is unsound when
the body is the one that panics. For example, `case int, string: panic(..)` with a string runs the
next case or the default in the model and panics in Go.

In `context.value` it is harmless: a `todoCtx` reaches `default`, whose `c.Value(key)` is
`emptyCtx.Value`, `nil`, as the skipped case returns. L1 is proved over the translation as it is.

The only multi-type cases in the translations etcd-grove and Perennial check in are these two
(a grep for the pattern). The fix goes through `.agents/skills/fix-semantics/SKILL.md` as its own
bug, with the user's sign-off. It is not part of this proposal.

## 7. As implemented (2026-11-08)

- `Perennial/Proof/context/CtxValue.lean` (not `Value.lean`: a proof file of the Go function `value`
  would be `value.lean`). `ctxValue x k R := ∃ l, ctxChain k R x l`, where `ctxChain` walks a list of
  links (`CtxLink.cancel c`, `.timer c`, `.valCtx q key val`) ending at a root (`Background()`,
  `TODO()`, or a context of another type with its own `Value` spec: `foreignCtxValue`, section 9).
  Persistent, not sealed (it is
  a description, and clients only build it with the laws).
- The key premise of L2/L3 is `notIntPtrKey k` (`k` holds no `*int`), not `k ≠ &cancelCtxKey`: an
  interface comparison of two `*int`s compares their values, which the model reduces only for a
  pointer value, so a non-`*int` key is what is needed and what every client key is.
- L4's comparison premise `keyEqOk k key` is stated at the comparison's own step
  (`CheckComparable t ;; GoOp GoEquals t (v, v')`) for both orders, the form the interface rule
  reduces `==` on two `any`s of the same dynamic type to. `keyEqOk_of_ty_ne` gives it for keys of
  different dynamic types, `keyEqOk_of_go_eq` for two keys of one type whose `==` is equality of
  values.
- The constructors' posts gain `ctxValueFrom parent ctx'` (`□ ∀ k R, ⌜notIntPtrKey k⌝ -∗ ctxValue
  parent k R -∗ ctxValue ctx' k R`): `WithCancel.spec`, `wp_WithCancel_any`,
  `wp_WithCancel_Background` (`parent = backgroundCtxVal`, with `ctxValue_background`),
  `WithDeadlineCause.spec`, `WithDeadline.spec`, `WithTimeout.spec` and the three `*_Background`
  deadline results.
- Results: `wp_value`, `ctxValue_Value` (both take `isPkgInit context`), `ctxValue_mono`, the laws
  `ctxValue_background`, `ctxValue_todo`, `ctxValue_cancel`, `ctxValue_timer`, `ctxValue_valueCtx`,
  `ctxValue_other`, and `ctxValueFrom_cancel`, `ctxValueFrom_timer`.


## 8. `*valueCtx` is a context (2026-12-02)

Requested by etcd-grove (`metadata.AppendToOutgoingContext`'s post needs `isContext` of the new
`*valueCtx`). Proofs only: no axiom, no trusted code.

- **`isContext parent s` alone does not suffice.** Three of `isContext`'s clauses of the child are
  its parent's (`Deadline`, `Done`, `Err` are promoted from the embedded `Context`; `"#HErrDone"`,
  `"#HDoneFresh"`, `"#HClosedchan"` do not mention the context's value). But the child's
  `Value(&cancelCtxKey)` is `value(parent, &cancelCtxKey)`, which does not call `parent.Value`: for
  a `*cancelCtx` or a `*timerCtx` it returns the `*cancelCtx` it finds itself, and it walks a
  `*valueCtx`'s fields. `isContext` specifies only the parent's methods (`"#HValue"`, and
  `"#HParentCC"` the whole call `parentCancelCtx(parent)`), so neither the child's `"#HValue"` nor
  its `"#HParentCC"` (whose `parentCancelCtx(child)` needs the `*cancelCtx` `value` finds to have
  the child's Done channel) follows.
- **The strengthening: `innerCancelCtx x s`** (`ValueCtxContext.lean`, persistent): `value(x,
  &cancelCtxKey)` and `x.Value(&cancelCtxKey)` return a `*cancelCtx` `pc` (`ctxValue` at the key
  `&cancelCtxKey`) with `s`'s ghost names (`isCancelCtxOf pc s.Done_gn Pp`) and `□ (□ Pp -∗
  s.PDone)`. Laws: `innerCancelCtx_cancelCtx` (from `isCancelCtxCtx`, which `WithCancel.spec`,
  `wp_WithCancel_ctx`, `wp_WithCancel_Background`, `_TODO` give), `innerCancelCtx_timer`,
  `innerCancelCtx_valueCtx`, `innerCancelCtx_weaken`.
- **`ctxChain` gains two roots at the key `&cancelCtxKey`**: a `*cancelCtx` `c` (answers `c`) and a
  `*timerCtx` `c` (answers `tcc c`), where `value` stops (laws `ctxValue_cancel_key`,
  `ctxValue_timer_key`). `ctxValue`'s meaning is unchanged (both `x.Value(k)` and `value(x, k)`
  return a result satisfying `R`); it is now provable of more contexts. Every existing law,
  `wp_value` and `ctxValue_Value` are unchanged in statement.
- **Results**: `isContext_valueCtx` (key not `&cancelCtxKey`, `keyEqOk cancelCtxKeyAny key`),
  `isContext_valueCtx_notIntPtr` (key no `*int`), both also giving the child's `innerCancelCtx`;
  `wp_parentCancelCtx_inner`; and `wp_WithValue_ctx`, `WithValue` over `isContext parent s ∗
  innerCancelCtx parent s`. No existing statement changes.
- **Done (2026-12-11): `isParentCtx` widened to contexts that are never done.** `isParentCtx
  parent` is `nilDoneCtx parent ∨ ∃ s, isContext parent s`, where `nilDoneCtx parent` (`Base.lean`)
  is: `parent` is not a `stopCtx`, and its `Done()` returns `nil`. That is all `removeChild`
  (`wp_parentCancelCtx_nilDone`) and `propagateCancel` (its spec's first case is now `nilDoneCtx
  parent`, `wp_propagateCancel_nilDone`) use of such a parent. `Background()` and `TODO()` are
  `nilDoneCtx` (`nilDoneCtx_background`, `_todo`; `isParentCtx_background`, `_todo` replace the old
  `unfold isParentCtx; ileft; ipureintro; exact Or.inl rfl`), and so is a `*valueCtx` over one
  (`nilDoneCtx_valueCtx`, `Done` promoted). `ctxBg c` (`CtxBg.lean`): `c` is `Background()`,
  `TODO()` or a chain of `*valueCtx`s over one with `WithValue`'s read-only fields; it gives
  `nilDoneCtx c` and `deadlineSpec c none` (by induction on the chain), and
  `wp_WithCancel_ctxBg` (`WithCancel` of such a chain, as `wp_WithCancel_Background`) follows from
  `wp_WithCancel_gen`. `CtxBgTest.lean` is the client-shaped corollary (net/http's `conn.serve`
  chain).
- **Not done: `innerCancelCtx` in the deadline constructors' posts.** `WithDeadlineCause.spec`
  etc. give only `isContext` of their `*timerCtx`; adding `innerCancelCtx` there changes their
  posts (and every client's destructuring pattern). `innerCancelCtx_timer` is the law to use.

## 9. The root of another type is caller-supplied (2026-12-16)

`ctxChain`'s root "a context of another type" (`⌜x.ty ∉ valueSpecialTypes⌝ ∗ □ WP of x.Value(k)`)
is the named definition `foreignCtxValue x k R`, whose body is `callerSupplied (…)`
(`Perennial/Proof/CallerSupplied.lean`, the identity): a fact the package's specs only pass on, about
a context the caller supplied and whose `Value` method the caller specifies. The meaning of
`ctxChain` is unchanged; the mark lets a reader of statements (etcd-grove's pin gate) tell this
caller-supplied method from one a spec claims of the package's own values. New:
`foreignCtxValue_eq`, `foreignCtxValue_intro`, `foreignCtxValue_elim` and the law `ctxValue_foreign`
(`ctxValue_other` is kept, through it).

## 10. `isContext` carries its innermost `*cancelCtx` (2026-12-16)

Requested by etcd-grove (#94, option (P), approved by its coordinator): a `*valueCtx` over *any*
`isContext` context should be a context, without the extra premise `innerCancelCtx` of section 8
(etcd-grove's exported contracts take `isContext` of contexts they did not build, and `withVersion`'s
and `WithRequireLeader`'s bodies wrap such a context in a `*valueCtx`). Proofs and definitions only:
no axiom, no trusted code.

- **`isContextDef` gains a last clause, `"#HInner" ∷ innerCancelCtx c s`**: the chain form
  (`ctxValue c cancelCtxKeyAny (· = ptr pc)`, with `isCancelCtxOf pc s.Done_gn Pp ∗ □ (□ Pp -∗
  s.PDone)`) of what `"#HValue"` and `"#HParentCC"` say in WP form. `innerCancelCtx` and the
  definitions it is written in (`ctxChain`, `ctxValue`, `foreignCtxValue`, `keyEqOk`, `notIntPtrKey`,
  `CtxLink`, `valueSpecialTypes`, `ctxValueFrom`, `vctxField`; and `backgroundCtxVal`, `todoCtxVal`,
  `ctxField`, `tcc`) move into `Base.lean`, names and statements unchanged; `innerCancelCtx_weaken`
  moves with them. `CtxValue.lean` keeps the laws.
- **`"#HValue"` and `"#HParentCC"` are kept** although they follow from `"#HInner"` and `"#HDone"`
  (`ctxValue_Value`, `wp_parentCancelCtx_inner_of`): deriving `"#HParentCC"` needs
  `sync.atomic.Value.Load.spec`, which their users (`propagateCancel`, `removeChild`, ...) do not take.
- **Producers**: `isContext_cancelCtx_of` (`pc = c`, `ctxValue_cancel_key`), `isContext_timerCtx_of`
  (`pc = tcc c`, `ctxValue_timer_key`), `isContext_valueCtx_of` (`innerCancelCtx_valueCtx` from the
  parent's `"#HInner"`), `isContext_weaken` (`innerCancelCtx_weaken`). No new premise.
- **New statements**: `isContext_valueCtx[_notIntPtr][_of]` and `wp_WithValue_ctx` take `isContext p s`
  only and give `isContext q s` only. New law `isContext_innerCancelCtx : isContext c s ⊢
  innerCancelCtx c s`. The `Background()` deadline triples (`wp_WithDeadlineCause_Background`, ...)
  keep `innerCancelCtx` in their posts (now redundant).
