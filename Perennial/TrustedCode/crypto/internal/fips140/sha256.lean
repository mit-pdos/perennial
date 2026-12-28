/- Opaque method bodies of the FIPS 140 SHA-256 implementation.
These names constrain the Go method table. They give no call specifications. -/
module

public import Perennial.Golang.Defn

@[expose] public section

namespace Perennial.crypto.internal.fips140.sha256

/-- Write invokes the untranslated SHA-256 compression function on full blocks. -/
opaque Digest.Write.impl [GooseExts] [GoGlobalContext] : val

/-- Sum finalizes a copy of the digest with the same untranslated block function. -/
opaque Digest.Sum.impl [GooseExts] [GoGlobalContext] : val

end Perennial.crypto.internal.fips140.sha256
