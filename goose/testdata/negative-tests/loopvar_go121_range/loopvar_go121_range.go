//go:build go1.21

package loopvar_go121_range

// A file whose language version is before go1.22 has one variable x for the
// whole loop, whose address every iteration takes.

func f(xs []int) []*int {
	var ps []*int
	for _, x := range xs { // ERROR loop variable x is captured or its address taken, and this file's language version go1.21 (before go1.22) shares it among the iterations
		ps = append(ps, &x)
	}
	return ps
}
