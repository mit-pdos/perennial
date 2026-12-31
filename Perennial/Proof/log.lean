/-
The proofs of the Go `log` package: the shared definitions (`Base`, its `isPkgInit`) and the
linked results (`Link`): `log.wp_initialize'`, `log.wp_Printf`, `log.wp_Fatal`, `log.wp_Fatalf`,
`log.wp_Fatalln`, `log.wp_New` and the `Logger` methods `New` calls.
-/
module

public import Perennial.Proof.log.Base
public import Perennial.Proof.log.Link

@[expose] public section
