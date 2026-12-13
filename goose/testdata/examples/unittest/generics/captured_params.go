package generics

// Type parameters named like a name the translation uses where their Lean
// binders are bound. Goose decorates every type parameter's binders
// (glang.TypeParamName: «T#tp», «T#tp'»), so none captures it.

// CaptureSelf's parameter is named like the type (#724).
type CaptureSelf[CaptureSelf any] struct {
	X CaptureSelf
}

func (c CaptureSelf[T]) Get() T {
	return c.X
}

// captureSelfFunc's parameter is named like the function.
func captureSelfFunc[captureSelfFunc any](x captureSelfFunc) captureSelfFunc {
	return x
}

// CaptureField's parameters are named like its fields, whose projections
// (A', Index') are the parameters' binders (#726).
type CaptureField[A any, Index any, B any] struct {
	A     A
	Index Index
	b     B
	_     uint64
}

func (c *CaptureField[A, Index, B]) SetA(a A) {
	c.A = a
}

// captureAnonField returns an unnamed struct with a field named like its
// parameter.
func captureAnonField[A any](x A) struct{ A A } {
	return struct{ A A }{A: x}
}

// CaptureOther is a package type that captureMentioned mentions without
// naming it, through a call.
type CaptureOther struct {
	Y uint64
}

func mkCaptureOther() CaptureOther {
	return CaptureOther{Y: 1}
}

func captureMentioned[CaptureOther any](x CaptureOther) uint64 {
	o := mkCaptureOther()
	_ = x
	return o.Y
}

// CaptureSig's parameter is named like a package type a method's signature
// mentions: the TypeAssumptions class states the methods' signatures in the
// type's own parameters.
type CaptureSig[CaptureOther any] struct {
	X CaptureOther
}

func (c CaptureSig[T]) Other() CaptureOther {
	return mkCaptureOther()
}

// CaptureFramework's parameters are named like framework names: loc, which
// goose prints Loc, and GoSlice.
type CaptureFramework[loc any, GoSlice any] struct {
	A loc
	B *loc
	C GoSlice
	D []GoSlice
}

// CaptureFree's parameters are named like nothing the translation uses.
type CaptureFree[T any, K comparable] struct {
	X T
	M map[K]T
}

// captureAnonShared and CaptureAnonShared use the same unnamed struct type
// in their own parameter A; CaptureAnonShared also has a field named A.
func captureAnonShared[A any](x struct{ v A }) A {
	return x.v
}

type CaptureAnonShared[A any] struct {
	w struct{ v A }
	u struct{ A uint64 }
}

// captureInfer's call to captureInferG infers its type arguments, which the
// translation writes out: CaptureElem, the package type.
type CaptureElem struct{ v uint64 }

type captureElems []CaptureElem

func captureInferG[T any, S ~[]T](s S) uint64 {
	return uint64(len(s))
}

func captureInfer[CaptureElem any](xs captureElems, e CaptureElem) uint64 {
	_ = e
	return captureInferG(xs)
}

// CapturePromoted's parameter is named like a package type a promoted
// method's signature mentions.
type CaptureFoo struct{ a uint64 }

type CaptureInner struct{}

func (CaptureInner) M() CaptureFoo {
	return CaptureFoo{a: 1}
}

type CapturePromoted[CaptureFoo any] struct {
	CaptureInner
	x CaptureFoo
}

// CaptureHead's parameter is named like the first component of the package's
// own namespace, which the generated proof qualifies names with.
type CaptureHead[github_com any] struct {
	x github_com
}

func useCaptured() uint64 {
	s := CaptureSelf[uint64]{X: 1}
	f := CaptureField[uint64, bool, string]{A: 2}
	f.SetA(3)
	a := captureAnonField[uint64](4)
	g := CaptureSig[bool]{}
	var x uint64 = 5
	fw := CaptureFramework[uint64, uint64]{A: 6, B: &x, C: 7}
	fr := CaptureFree[uint64, bool]{X: 8}
	other := g.Other()
	sh := CaptureAnonShared[uint64]{}
	pr := CapturePromoted[bool]{}
	hd := CaptureHead[uint64]{x: 10}
	return s.Get() + captureSelfFunc[uint64](9) + f.A + a.A + other.Y +
		fw.A + *fw.B + fw.C + fr.X + captureMentioned[bool](true) +
		captureAnonShared[uint64](struct{ v uint64 }{v: 11}) + sh.u.A +
		captureInfer[bool](nil, true) + pr.M().a + hd.x
}
