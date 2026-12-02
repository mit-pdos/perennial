/-
Trusted code for the Go `crypto/internal/fips140deps/godebug` package, in namespace
`crypto.internal.fips140deps.godebug` (as the generated package): `Value`, over `internal/godebug`,
which is not translated.
-/
module

public import Perennial.Golang.Defn.Pre
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace crypto.internal.fips140deps.godebug
section code
variable [GooseExts] [GoGlobalContext]

/-- `Value(name string) string` (`return godebug.New(name).Value()`): the run's GODEBUG setting
`name`. Modelled for `"#fips140"` only, the name its one translated caller passes
(`crypto/internal/fips140`'s `init`): Go looks the setting up (`internal/godebugs` lists
`fips140`, so the "not listed" panic is unreachable) and returns its text,
`crypto.fips140.godebugFips140`, or `""` when the setting carries a `#`-pattern that the caller's
stack does not match (`bisect.Matcher.Stack`, which may print a match line to standard error); it
cannot panic. The model returns either, an arbitrary choice. For any other name it is stuck. Not
modelled: `internal/godebug`'s own state (no translated code reads it), standard error. -/
noncomputable def Value.impl : val :=
  λ: "name",
    if: "name" =⟨go.string⟩ #(go!"#fips140")
    then (if: ArbitraryInt =⟨go.int64⟩ #(W64 0)
          then #crypto.fips140.godebugFips140
          else #(go!""))
    else Panic "not modelled"

end code
end crypto.internal.fips140deps.godebug

end Perennial
