/-
The proofs of the Go `syscall` package: the shared definitions (`Base`, its `isPkgInit`) and the
linked results (`Link`), `syscall.wp_initialize'`, `syscall.wp_Exit`, `syscall.wp_envGet`,
`syscall.wp_Getenv`.
-/
module

public import Perennial.Proof.syscall.Base
public import Perennial.Proof.syscall.Link

@[expose] public section
