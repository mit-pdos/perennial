package gomodel

// Exit ends the process with status code: no deferred function runs, recover
// cannot stop it, and the code after the call is never reached. A model calls
// it where Go ends the process (the runtime's fatal), without importing
// syscall. It is translated Go over syscallExit (syscall.Exit, by its symbol),
// whose model is syscall.Exit's.
func Exit(code int) {
	syscallExit(code)
}
