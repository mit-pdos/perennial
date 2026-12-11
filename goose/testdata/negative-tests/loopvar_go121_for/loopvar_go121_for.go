//go:build go1.21

package loopvar_go121_for

// A file whose language version is before go1.22 has one variable i for the
// whole loop, which the closures share.

func f() []func() int {
	var fs []func() int
	for i := 0; i < 3; i++ { // ERROR loop variable i is captured or its address taken, and this file's language version go1.21 (before go1.22) shares it among the iterations
		fs = append(fs, func() int { return i })
	}
	return fs
}
