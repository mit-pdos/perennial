/-
`callerSupplied P`: `P`, marked as a fact about a value the caller supplied.

A spec of a library function that takes a value of an interface type (an `error`, a
`context.Context`, ...) from its caller can only pass on what the caller says of that value: the
WP of the value's own methods comes from the caller, and the function relays it (a pass-through).
Such a fact is written `callerSupplied P`; the definition is the identity (`callerSupplied_eq`),
so the mark changes no statement's meaning. It exists for tools that read statements: the pin gate
of etcd-grove (`etc/PinCheck.lean`) reports an interface method under `callerSupplied` as
caller-supplied (`cs`), never as pinned, since the statement does not claim the method's
behaviour for the library's own values.
-/
module

public import Iris.BI
public import Iris.ProofMode

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

section
variable {PROP : Type _} [BI PROP]

/-- **`P`, a fact about a value the caller supplied (a pass-through).** The identity: it marks
that the statement relays what its caller said of a value the caller handed in (for example the
WP of that value's own interface methods), rather than claiming it of a value the function makes.
The pin gate (etcd-grove `etc/PinCheck.lean`) reports interface methods under it as
caller-supplied (`cs`), never as pinned. -/
def callerSupplied (P : PROP) : PROP := P

theorem callerSupplied_eq (P : PROP) : callerSupplied P = P := rfl

theorem callerSupplied_intro (P : PROP) : P ⊢ callerSupplied P := .rfl

theorem callerSupplied_elim (P : PROP) : callerSupplied P ⊢ P := .rfl

instance callerSupplied_persistent (P : PROP) [h : Persistent P] :
    Persistent (callerSupplied P) := h

instance callerSupplied_affine (P : PROP) [h : Affine P] : Affine (callerSupplied P) := h

instance callerSupplied_absorbing (P : PROP) [h : Absorbing P] : Absorbing (callerSupplied P) := h

instance callerSupplied_timeless (P : PROP) [h : Timeless P] : Timeless (callerSupplied P) := h

end

end Perennial
