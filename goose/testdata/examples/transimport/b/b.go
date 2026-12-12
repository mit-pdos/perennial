// Package b returns values of types of package c; its configuration
// axiomatizes its functions and does not import c, so importing b does not
// bring c's module.
package b

import "github.com/mit-pdos/perennial/goose/testdata/examples/transimport/c"

func New() *c.T { return &c.T{} }

func NewV() c.V { return c.V{} }
