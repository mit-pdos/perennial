package unsafe_stringdata

import "unsafe"

func data(s string) *byte {
	return unsafe.StringData(s) // ERROR unsafe.StringData
}
