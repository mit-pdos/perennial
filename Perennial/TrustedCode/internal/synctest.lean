/-
Trusted model of `internal/synctest` (namespace `internal.synctest`, as the
generated package).
-/
module

public import Perennial.Golang.Defn.Pre

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace internal.synctest
section code
variable [GooseExts] [GoGlobalContext]

def Run.impl : val := λ: "f", Panic "not supported"

def IsInBubble.impl : val := λ: <>, #false

/-! `Associate[T](p *T) Association`, `Disassociate[T](p *T)` and `IsAssociated[T](p *T) bool`
(go1.26.11 `internal/synctest/synctest.go`) call the runtime's `synctest_associate`,
`synctest_disassociate` and `synctest_isAssociated` (`runtime/synctest.go:437-454`, push linknames),
which read and set the bubble special of `p`. Go's `sync.WaitGroup` calls them only in a bubble
(`sync/waitgroup.go`: `Associate` under `synctest.IsInBubble()`, `Disassociate` when the group is
bubbled, `IsAssociated` when the state has the bubble flag, which only a bubbled `Add` sets). The
model has no bubbles (`IsInBubble` is false, `Run` is stuck), so the three are stuck: less defined
than Go, which outside a bubble dereferences the goroutine's nil bubble (`getg().bubble.id`,
`:439`, `:453`) or removes a special no goroutine set (`:446`). -/

def Associate.impl (T : go.GoType) : val := λ: "p", Panic "synctest: no bubbles in the model"

def Disassociate.impl (T : go.GoType) : val := λ: "p", Panic "synctest: no bubbles in the model"

def IsAssociated.impl (T : go.GoType) : val := λ: "p", Panic "synctest: no bubbles in the model"

end code
end internal.synctest

end Perennial
