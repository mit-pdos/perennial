/-
The proofs of the Go `crypto/internal/rand` package: the shared definitions (`Base`: the default
reader, `isPkgInit`), the linked results (`Link`), `crypto.internal.rand.wp_<F>` for each function `F`, and
`Results` (the default reader keeps the `io.Reader` contract).
-/
module

public import Perennial.Proof.crypto.internal.rand.Base
public import Perennial.Proof.crypto.internal.rand.Link
public import Perennial.Proof.crypto.internal.rand.Results

@[expose] public section
