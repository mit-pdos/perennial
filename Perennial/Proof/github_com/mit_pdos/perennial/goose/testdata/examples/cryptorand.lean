/-
The proofs of `github.com/mit-pdos/perennial/goose/testdata/examples/cryptorand`, an example of a
program over `crypto/rand`'s default reader (`io.ReadFull` of `rand.Reader`, and `rand.Read`):
the shared definitions (`Base`) and the linked results (`Link`).
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Link

@[expose] public section
