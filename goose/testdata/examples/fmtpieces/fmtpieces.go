// Package fmtpieces is an example of a program that sees the pieces in which fmt's printer appends
// to its buffer. Fprintf hands its buffer to w.Write, and the pool hands the same printer, so the
// same buffer, to a later Fprintf. A writer that keeps the slice (which the documentation of
// io.Writer forbids, but nothing prevents) reads in it what the later call appended before an
// append that did not fit moved the printer to a new array.
package fmtpieces

import "fmt"

// keep is a writer that keeps the slice Write receives.
type keep struct{ saved []byte }

func (k *keep) Write(b []byte) (int, error) {
	k.saved = b
	return len(b), nil
}

// discard is a writer that does nothing.
type discard struct{}

func (discard) Write(b []byte) (int, error) { return len(b), nil }

// Kept prints "ab" and then s with one Fprintf, and returns what a slice kept from an earlier Write
// of "XXXXXXXX" holds after it. If s does not fit the buffer, that is
//   - "XXXXXXXX", if the pool gave the second Fprintf another printer;
//   - "abXXXXXX", if it gave the same one: "ab" fits the buffer, and s, appended after it, does not.
//
// A printer that appended "abs..." at once would never give the second.
func Kept(s string) string {
	k := &keep{}
	fmt.Fprintf(k, "XXXXXXXX")
	fmt.Fprintf(discard{}, "ab%s", s)
	return string(k.saved)
}
