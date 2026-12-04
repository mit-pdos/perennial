/-
The proofs of the Go `strings` package: the shared definitions (`Base`) and the linked
results (`Link`), `strings.wp_<F>` for each function `F`, and `BuilderWriter` (a `*Builder` is
`fmt.Fprintf`'s writer, `strings.Builder.writeSpec`).
-/
module

public import Perennial.Proof.strings.Base
public import Perennial.Proof.strings.Link
public import Perennial.Proof.strings.Results
public import Perennial.Proof.strings.BuilderWriter

@[expose] public section
