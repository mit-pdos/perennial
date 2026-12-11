package semantics

// A value of a type parameter is converted to an interface wherever Go assigns
// it to one: an argument, a result, an assignment, a composite literal element.
// Likewise a conversion from one type parameter to another.

func genericAnyArg(x any) any {
	return x
}

func genericToAny[T any](x T) any {
	var y any
	y = x
	if genericAnyArg(x) != y {
		return nil
	}
	return x
}

func genericSliceOfAny[T any](x T) []any {
	return []any{x}
}

func genericFuncToAny[T any](f func() T) func() any {
	return func() any { return f() }
}

func testGenericToInterface() bool {
	var p *int = new(int)
	var e any = p
	var i any = 3
	return genericToAny(p) == e && genericToAny(3) == i &&
		genericToAny(e) == e && genericToAny[any](nil) == nil
}

func testGenericToInterfaceLiteralClosure() bool {
	var e any = 3
	return genericSliceOfAny(3)[0] == e && genericFuncToAny(func() int { return 3 })() == e
}

// An explicit conversion between two type parameters with the same constraint
// converts the value (here a float64 to an int, truncating).
func genericConvertTP[T, U ~int | ~float64](x U) T {
	return T(x)
}

func testGenericConvertTypeParams() bool {
	return genericConvertTP[int](3.5) == 3 && genericConvertTP[float64](2) == 2.0
}

type comparableOnly interface {
	comparable
}

type comparableObject interface {
	comparable
	Name() string
}

type comparableSubObject interface {
	comparableObject
	ID() uint64
}

type namedObject struct {
	name string
	id   uint64
}

func (n namedObject) Name() string {
	return n.name
}

func (n *namedObject) ID() uint64 {
	return n.id
}

func sameComparable[T comparableOnly](a, b T) bool {
	return a == b
}

func sameComparableObject[T comparableObject](a, b T) bool {
	return a == b && a.Name() == b.Name()
}

func sameComparableSubObject[T comparableSubObject](a, b T) bool {
	return a == b && a.Name() == b.Name() && a.ID() == b.ID()
}

func testComparableInterface() bool {
	o1 := namedObject{name: "k8s", id: 1}
	o2 := namedObject{name: "k8s", id: 1}
	o3 := namedObject{name: "etcd", id: 2}
	var x any = 3
	var y any = 3
	return sameComparable(1, 1) && !sameComparable(1, 2) &&
		sameComparable(x, y) &&
		sameComparableObject(o1, o2) && !sameComparableObject(o1, o3) &&
		sameComparableSubObject(&o1, &o1) && !sameComparableSubObject(&o1, &o2)
}
