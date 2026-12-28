/-
Trusted code for the Go `crypto/internal/fips140` package, in namespace `crypto.internal.fips140`
(as the generated package): `stuck`, the stuck point of its Go model
(`goose/model/overlay/crypto/internal/fips140`).
-/
module

public import Perennial.Golang.Defn.Pre
public import Perennial.TrustedCode.internal.gomodel

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace crypto.internal.fips140
section code
variable [GooseExts] [GoGlobalContext]

/-- `stuck()`, a primitive stub of the model (Go body `select {}`): `internal.gomodel.Stuck`'s
model, no behaviour. -/
def stuck.impl : val :=
  internal.gomodel.Stuck.impl

/-- The runtime reads the current goroutine’s service indicator. The Go package
only declares this go:linkname function, so Goose has no body to translate. -/
opaque getIndicator.impl [GooseExts] [GoGlobalContext] : val

/-- The matching go:linkname declaration writes the indicator in the runtime.
Like the reader, it has no Go body in this package. -/
opaque setIndicator.impl [GooseExts] [GoGlobalContext] : val

end code
end crypto.internal.fips140

end Perennial
