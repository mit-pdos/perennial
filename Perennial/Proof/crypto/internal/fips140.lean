/-
The proofs of the Go `crypto/internal/fips140` package: the shared definitions (`Base`:
`isPkgInit`, FIPS 140-3 mode off) and the linked results (`Link`), `crypto.internal.fips140.wp_<F>` for each
function `F`.
-/
module

public import Perennial.Proof.crypto.internal.fips140.Base
public import Perennial.Proof.crypto.internal.fips140.Link

@[expose] public section
