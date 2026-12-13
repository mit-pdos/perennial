// The Go model of syscall.Getenv (Perennial/Code/syscall.toml, [model]) and
// the primitive it reads the environment through, envGet, spliced into
// env_unix.go (linux, the platform Perennial translates).

package syscall

import "internal/gomodel"

// envGet is the value of key in the environment the process was launched
// with: a primitive stub (trusted, Perennial/TrustedCode/syscall.lean: the
// operation Getenv of the OS extension named "os", whose state holds the
// environment; stuck without one). This Go body is
// for gc builds and difftests only: the value Go's Getenv reads, the text
// after the first '=' of the first entry of runtime_envs() that contains '='
// and whose text before its first '=' is key (copyenv keeps the first of
// duplicate keys and ignores entries without '='), and ""
// when there is none or key is empty.
func envGet(key string) string {
	if len(key) == 0 {
		return ""
	}
	for _, s := range runtime_envs() {
		for j := 0; j < len(s); j++ {
			if s[j] == '=' {
				if s[:j] == key {
					return s[j+1:]
				}
				break
			}
		}
	}
	return ""
}

// MODEL: Getenv (env_unix.go). Go's body: copyenv() (once: env maps each key
// to the index of its first entry in envs, runtime_envs() at package
// initialization, and later duplicates are blanked); "", false for the empty
// key; under envLock.RLock, i, ok := env[key], and if ok the text of envs[i]
// after its first '=', true; else "", false. Only Setenv, Unsetenv and
// Clearenv change env or envs, and none is translated or modelled (a call is
// stuck), so every call in a run reads the environment the process was
// launched with: envGet's value, which is "" for every key Go's Getenv finds
// no entry for (among them the empty key and keys containing '='), so these
// need no case of their own. envLock and the once are unobservable without a
// setter. found: true for a non-empty value; for "" the model does not know
// whether the key has an entry ("K=" or no entry), so it is chosen (both of
// Go's answers). Neither Go's body nor the model can panic.
func Getenv(key string) (value string, found bool) {
	if v := envGet(key); v != "" {
		return v, true
	}
	return "", gomodel.Choose()
}
