/-
The proofs of the Go `internal/testlog` package: the shared definitions (`Base`, its `isPkgInit`)
and the linked results (`Link`): `internal.testlog.wp_initialize'`, `internal.testlog.wp_PanicOnExit0`,
`internal.testlog.wp_Logger`, `internal.testlog.wp_Getenv`.
-/
module

public import Perennial.Proof.internal.testlog.Base
public import Perennial.Proof.internal.testlog.Link

@[expose] public section
