/-
The proofs of the Go `unicode` package (`SimpleFold`, `IsSpace` and the tables they read): the shared
definitions (`Base`), the orbits of `SimpleFold` (`Orbit`) and the linked results (`Link`),
`unicode.wp_<F>` for each function `F`.
-/
module

public import Perennial.Proof.unicode.Base
public import Perennial.Proof.unicode.Orbit
public import Perennial.Proof.unicode.Link

@[expose] public section
