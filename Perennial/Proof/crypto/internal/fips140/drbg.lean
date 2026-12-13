/-
The proofs of the Go `crypto/internal/fips140/drbg` package: the shared definitions (`Base`:
`isPkgInit`, no testing reader) and the linked results (`Link`), `crypto.internal.fips140.drbg.wp_<F>` for each function
`F`.
-/
module

public import Perennial.Proof.crypto.internal.fips140.drbg.Base
public import Perennial.Proof.crypto.internal.fips140.drbg.Link

@[expose] public section
