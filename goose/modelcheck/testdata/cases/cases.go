// Package cases holds the statements modelcheck must report, each marked with
// a "want" comment, and statements it must not report.
package cases

import "unsafe"

type meta struct{ a, b, c, d, e, f, g, h uint64 }

type withArray struct {
	H uint64
	A [8]uint64
}

type tagged struct {
	a uint64 `json:"a"`
	b uint64 `json:"b"`
}

type untagged struct{ a, b uint64 }

type small struct{ x uint32 }

// Pointer-free but not plain: reported all the same.
type padded struct {
	a uint8
	b uint64
}
type blank struct {
	a uint32
	_ uint32
}
type floats struct{ x float64 }
type bools struct{ b bool }
type empty struct{}

// Not pointer-free: never reported.
type ptrs struct{ p, q *int }
type strs struct{ s string }

type pair[T any] struct{ x, y T }

type twoPointers struct{ x, y *meta }
type twoSlices struct{ a, b []meta }

type inner struct{ A, B meta }
type embedsTwo struct {
	*inner
	other *inner
}
type node struct {
	next *node
	A, B meta
}

var global meta
var globalArr [4]meta

func copies(p, q *meta, wp, wq *withArray, s, t []meta, arr *[4]meta, buf []uint64) {
	*p = *q                                                               // want
	wp.A = wq.A                                                           // want
	s[0] = t[1]                                                           // want
	s[0], t[1] = t[1], s[0]                                               // want
	arr[1] = *p                                                           // want
	(*p) = (*q)                                                           // want
	*p = meta(*q)                                                         // want
	globalArr[0] = s[2]                                                   // want
	s[1:][0] = s[0]                                                       // want
	s[next()] = s[0]                                                      // want
	*(*meta)(unsafe.Pointer(&buf[1])) = *(*meta)(unsafe.Pointer(&buf[0])) // want
	*(*[8]uint64)(buf[1:9]) = *(*[8]uint64)(buf[0:8])                     // want
	*(*[8]uint64)(buf[1:9]) = [8]uint64(buf[0:8])                         // want
	(*withArray)(unsafe.Pointer(&buf[1])).A = [8]uint64(buf)              // want
	var x [2]untagged
	x[0] = untagged(*(*tagged)(unsafe.Pointer(&buf[0]))) // want
	for _, s[0] = range t {                              // want
	}
	*(*small)(unsafe.Pointer(&buf[0])) = *(*small)(unsafe.Pointer(&buf[1])) // want
}

// Copies through two loaded pointers or slices with one root (the review of
// draft 8): gc gives the chunked result on overlapping views.
func loadedBases(pr *twoPointers, ts *twoSlices, xs [][]meta, e *embedsTwo) {
	*pr.y = *pr.x       // want
	ts.b[0] = ts.a[0]   // want
	xs[1][0] = xs[0][0] // want
	e.A = e.other.B     // want
	e.B = e.A           // want
}

func pointerFreeNotPlain(pa, pb *padded, ba, bb *blank, fa, fb *floats, oa, ob *bools, ea, eb *empty) {
	*pa = *pb // want
	*ba = *bb // want
	*fa = *fb // want
	*oa = *ob // want
	*ea = *eb // want
}

// Arrays with pointers are reported: in safe Go, overlapping slices converted
// to a named and an unnamed array pointer are copied with a Move (the review
// of draft 9): gc gives 0 0 0 0 0 0 0 0 0 9 for strings 0 to 9. Structs with
// pointers are not: no view of one can partially overlap another.
type strArr [8]string

func withPointers(rp, rq *ptrs, sp, sq *strs, s []string, ap, aq *[2]*int) {
	*rp = *rq
	*sp = *sq
	*ap = *aq // want
	p := (*strArr)(s[1:9])
	q := (*[8]string)(s[0:8])
	*p = *q // want
}

// A base with a composite literal is never the same base: types.ExprString
// abbreviates literals (the review of draft 9).
type holder struct{ A meta }

func literalBases(p, q *holder) {
	[]*holder{p, q}[0].A = []*holder{q, p}[0].A // want
}

// Package-variable literals are built in place (the review of draft 9).
type withTwo struct {
	H uint64
	A [8]uint64
}

func get() *[8]uint64 { return new([8]uint64) }

var built = withTwo{A: *get()}             // want
var nested = [1]withTwo{{H: 1, A: *get()}} // want

var arrVar [8]uint64
var notBuilt = withTwo{H: 1, A: arrVar}
var notBuilt2 = withTwo{A: [8]uint64{1, 2}}

// A call gc may inline and build in place (the third review): mk's
// `return withTwo{A: *p}` becomes built.A = *P in the variable.
func mk(p *[8]uint64) withTwo { return withTwo{A: *p} }

var P *[8]uint64
var inlined = mk(P)                   // want
var inlinedNested = [1]withTwo{mk(P)} // want
var pointerResult = &withTwo{H: 1}    // a fresh object
var scalarResult = next()             // nothing to move
var pointerCall = func() *withTwo { return nil }()

func next() int { return 0 }

var freshElem = withTwo{A: *new([8]uint64)}

// A base allocated by the place itself (new, make, a literal) is a fresh
// object, which no other side can view.
func freshBases[T any](p *meta, s []meta, d *T, xs []T, n int) {
	*p = *new(meta)
	s[0] = *new(meta)
	*d = *new(T)
	xs[0] = *new(T)
	(&node{}).A = *p
	*p = new([4]meta)[1]
	[]meta{*p}[0] = s[1]
	*p = make([]meta, n)[0]
	for _, (&node{}).A = range s {
	}
	// A pointer loaded from a fresh object is not fresh.
	*[]*meta{p}[0] = s[0] // want
	*new(*meta) = p
	**new(*meta) = s[0] // want
}

func generic[T any](d, s *T, xs, ys []T, ps []pair[T]) {
	*d = *s       // want
	xs[0] = ys[1] // want
	ps[0].x = *s  // want
	// The same base.
	xs[0], xs[1] = xs[1], xs[0]
	ps[0] = ps[1]
	ps[0].x = ps[1].y
}

func sameBase(p *meta, s []meta, wp *withArray, arr *[4]meta, i, j int, n *node, ys [][4]meta, e *embedsTwo) {
	s[i], s[j] = s[j], s[i]
	s[i+1] = s[len(s)-1]
	*p = *p
	arr[0] = arr[3]
	(*arr)[1] = arr[2]
	var local [4]meta
	local[1] = local[2]
	*(*meta)(unsafe.Pointer(&wp.A)) = *(*meta)(unsafe.Pointer(&wp.A))
	n.A = n.B
	n.next.A = n.next.B
	ys[i][0] = ys[j][1]
	e.other.A = e.other.B
}

func notReported(p, q *meta, s []meta, m map[int]meta, f func() meta, rp, rq *ptrs, sp, sq *strs) {
	// A whole variable on either side.
	x := *p
	*p = x
	x = *q
	global = *p
	*p = global
	var y meta = *q
	_ = y
	// The right side is not read from memory.
	*p = f()
	*p = meta{a: q.a}
	*p = m[0]
	m[1] = *p
	// Integer copies are one load and one store.
	*(*uint64)(unsafe.Pointer(&p.b)) = *(*uint64)(unsafe.Pointer(&p.a))
	// A range into a whole variable.
	for _, x = range s {
	}
	_ = x
}

// Elements of one array through a variable and its reslices, each holding one
// value from its declaration on.
type metas []meta

func (s *metas) drop()   { *s = (*s)[1:] }
func (s metas) len() int { return len(s) }

func reslices[S ~[]E, E any](s S, t []meta, ys [][8]string, i, j int) {
	s2 := s[i:]
	s[i] = s2[j]
	s2[j] = s[i]
	s[i], s2[j] = s2[j], s[i]
	var s3 = (s2)[1:2:3]
	s3[0] = s[i]
	s4 := s[j:]
	s4[0] = s3[0] // two reslices of s
	s[i], s[j] = s[j], s[i]
	n, t2 := 1, t[1:]
	t[0].a, t[0] = 0, t2[n]
	func() { t[i] = t2[j] }()
	y2 := ys[1:]
	ys[i] = y2[j]
	for k := range t {
		t3 := t2[k:]
		t[0] = t3[0]
	}
	var u []meta
	u2 := u[0:]
	u[0] = u2[0]
	p := &s2[0] // the address of an element, not of s2
	_ = p
}

func resliceMethods(s metas, r metas, i, j int) {
	s2 := s[1:]
	_ = s2.len()
	s[i] = s2[j]
	r2 := r[1:]
	r2.drop()
	r[i] = r2[j] // want
}

func resliceChanged(a, b, c, d, e, f []meta, buf []uint64, i, j int) {
	a2 := a[1:]
	a[i] = a2[j] // want
	a2 = b
	b2 := b[1:]
	pb := &b2
	b[i] = b2[j] // want
	c2 := c[1:]
	c = d
	c[i] = c2[j] // want
	d2 := d[1:]
	func() { d2 = c }()
	d[i] = d2[j] // want
	e2 := e[1:]
	set := func() { (e) = c }
	set()
	e[i] = e2[j] // want
	f2 := f[1:]
	for _, f2 = range [][]meta{c} {
	}
	f[i] = f2[j] // want
	_ = pb
}

func resliceOther(s, t []meta, ss [][]meta, arr *[4]meta, x any, i, j int) (r []meta) {
	t2 := t[1:]
	s[i] = t2[j] // want
	// Not a reslice of a variable.
	s2 := ss[0][1:]
	ss[0][i] = s2[j] // want
	a2 := arr[1:]
	arr[i] = a2[j] // want
	s3 := metas(s)[1:]
	s[i] = s3[j] // want
	// A return statement assigns r.
	r2 := r[1:]
	defer func() { r[i] = r2[j] }() // want
	for _, u := range ss {
		u2 := u[1:]
		u[i] = u2[j] // want
	}
	switch v := x.(type) {
	case []meta:
		v2 := v[1:]
		v[i] = v2[j] // want
	}
	g2 := globalSlice[1:]
	globalSlice[i] = g2[j] // want
	return t
}

var globalSlice []meta

type aMap[E any] interface{ ~map[int]E }

func resliceTypeParams[M aMap[E], E any, L interface {
	aSlice[E]
	len() int
}](m M, l L, i, j int) {
	m[i] = m[j] // want
	l[i] = l[j]
	l2 := l[1:]
	l[i] = l2[j]
}

type aSlice[E any] interface{ ~[]E }
