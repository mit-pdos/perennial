/-
The builtins on a named slice type `S` (`type S []E`) unfold by the slice rules, which take
every type of underlying type `[]E` and name `S` itself in their closures (`append_slice`:
`Slice S`, `FuncResolve go.len [S]`, ...). An equation `functions append [S] =
functions append [[]E]` would equate two different closures and give `S = []E`, so the
semantics has none (for `append`, `copy` and `clear`; `make` has one at map types only,
`PredeclaredSemantics.make1_underlying`/`make2_underlying`). The proof of `False` below, at
`sort.IntSlice` (`type IntSlice []int`), must fail: `fail_if_success` errors if it goes through.
-/
module

public import Perennial.Code.sort

@[expose] public section

-- the tactics after the step that must fail never run
set_option linter.unreachableTactic false

namespace Perennial

section
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

example [go.CoreSemantics] [go.SliceSemantics] [sort.Assumptions] : True := by
  fail_if_success
    suffices False from this.elim
    haveI : go.NotNamed (go.SliceType go.int) := ⟨trivial⟩
    haveI hu : go.SliceType go.int ↓u go.SliceType go.int := go.CoreSemantics.underlying_not_named
    haveI hS : sort.IntSlice.ty ↓u go.SliceType go.int :=
      ⟨sort.IntSlice.TypeAssumptions.underlying.underlying_unfold.trans hu.is_underlying⟩
    have h1 := (go.SliceSemantics.append_slice (st := sort.IntSlice.ty)
      (elem_type := go.int)).func_unfold
    have h2 := (go.SliceSemantics.append_slice (st := go.SliceType go.int)
      (elem_type := go.int)).func_unfold
    rw [go.SliceSemantics.append_underlying, hS.is_underlying, h2] at h1
    simp [sort.IntSlice.ty] at h1
  trivial
end

end Perennial
