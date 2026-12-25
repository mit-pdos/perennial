/-
The proofs of the Go `io` package: the shared definitions (`Base`, its `isPkgInit`; `Reader`,
the contract of an `io.Reader`; `ByteReader`, that of an `io.ByteReader`; `Multi`, the readers
of a `MultiReader`; `Writer`, a call of an `io.Writer`'s `Write`, and the writers of a
`MultiWriter`), the linked results (`Link`), `io.wp_<F>` for each function `F` (`ReadAtLeast`,
`ReadFull`, `MultiReader`, ...), and `Results` (a `*multiReader` is a reader).
-/
module

public import Perennial.Proof.io.Base
public import Perennial.Proof.io.Reader
public import Perennial.Proof.io.ByteReader
public import Perennial.Proof.io.Multi
public import Perennial.Proof.io.Writer
public import Perennial.Proof.io.Link
public import Perennial.Proof.io.Results

@[expose] public section
