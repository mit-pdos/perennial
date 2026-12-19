// Package c is imported by b, but not by transimport.
package c

type T struct{ n uint64 }

func (t *T) Get() uint64 { return t.n }

type V struct{ n uint64 }

func (v V) Val() uint64 { return v.n }
