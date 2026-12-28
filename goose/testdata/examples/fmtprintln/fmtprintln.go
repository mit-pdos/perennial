// Package fmtprintln is an example of a program that needs the exact output of fmt.Fprintln: the
// operands as %v prints them, a space between every two, and a newline (as net/http.Error writes
// its message).
package fmtprintln

import "fmt"

// record is a writer that keeps a copy of what Write receives.
type record struct{ got string }

func (r *record) Write(b []byte) (int, error) {
	r.got = string(b)
	return len(b), nil
}

// Println prints a string, an integer and a string with one Fprintln, and panics if the bytes are
// not exactly Go's.
func Println() string {
	r := &record{}
	fmt.Fprintln(r, "a", 12, "b c")
	if r.got != "a 12 b c\n" {
		panic("Fprintln")
	}
	return r.got
}
