package unsafe_sizeof_generic

import "unsafe"

func sz[T any](x T) uintptr {
	return unsafe.Sizeof(x) // ERROR builtin that isn't an ident
}
