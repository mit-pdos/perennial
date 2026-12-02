// The Go model of crypto/internal/sysrand.Read (Perennial/Code/crypto/internal/sysrand.toml,
// [model]), spliced into rand.go in place of the real declaration.

package sysrand

import (
	"internal/gomodel"
)

// MODEL: Read is the operating system's random source. Go's Read starts, on its first call, a
// one-minute timer whose function (warnBlocked) only prints to standard error, stopped when Read
// returns; it then calls read, the getrandom system call on chunks of b (linux: unix.GetRandom,
// the vDSO's vgetrandom or syscall.Syscall), retrying on EINTR, or on ENOSYS reads /dev/urandom
// through os, and if read fails it calls fatal (go:linkname to the runtime's fatal: it writes the
// message to standard error and the process exits with status 2; no deferred function runs and
// recover cannot stop it). Neither system call, nor fatal, has semantics. So Go's Read fills b
// entirely and returns, or writes some of b and ends the process, or blocks; it cannot panic. The
// model writes an arbitrary byte to every element of b, then, an arbitrary choice, returns or
// ends the process: Go's fatal ends it with status 2, runs no deferred function, and recover
// cannot stop it; the model's goroutine never returns (an empty loop: internal/gomodel has no exit
// primitive, and the overlay imports no syscall, so that a program may translate a syscall of its
// own) while the others keep running, which are AngelicExit's executions (syscall.Exit's model);
// only the exit status is unobserved. Each of Go's outcomes is one of the model's (an element Go
// leaves unwritten holds its old value, one of the model's bytes), and a Read that blocks is a
// prefix of a model run. Not modelled: the bytes' distribution, standard error, the exit status.
func Read(b []byte) {
	for i := range b {
		b[i] = byte(gomodel.ChooseUint64())
	}
	if gomodel.Choose() {
		for {
		}
	}
}
