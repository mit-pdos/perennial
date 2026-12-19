// Package transimport uses types of package c, which it does not import: b's
// functions return them, and their methods are called on the results.
package transimport

import "github.com/mit-pdos/perennial/goose/testdata/examples/transimport/b"

func get() uint64 {
	return b.New().Get()
}

func val() uint64 {
	v := b.NewV()
	return v.Val()
}
