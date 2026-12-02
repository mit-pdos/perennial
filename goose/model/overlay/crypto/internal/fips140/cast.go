// The Go model of crypto/internal/fips140.CAST (Perennial/Code/crypto/internal/fips140.toml,
// [model]), spliced into cast.go in place of the real declaration.

package fips140

import "strings"

// MODEL: CAST is Go's body up to its Enabled check; the rest, which runs the self-test f, ends
// the process through fatal (go:linkname to the runtime's fatal, no Go body) if it fails, and in
// debug mode prints with println (which goose does not translate), is stuck: the model is less
// defined than Go there. With FIPS 140-3 mode off (Enabled false) the model and Go both return
// after the name check.
func CAST(name string, f func() error) {
	if strings.ContainsAny(name, ",#=:") {
		panic("fips: invalid self-test name: " + name)
	}
	if !Enabled {
		return
	}
	stuck()
}

// stuck is the model's stuck point (internal/gomodel.Stuck, which crypto/internal/fips140 may
// not import: the go command lets it import only crypto/internal packages). A primitive stub:
// its GooseLang model is internal/gomodel.Stuck's (Perennial/TrustedCode/crypto/internal/fips140.lean).
func stuck() {
	select {}
}
