// Package unimportedalias uses a value whose type is an alias declared in a
// package it does not (and, being internal, cannot) import, as
// k8s.io/utils/net.ParseIPSloppy returns
// k8s.io/utils/internal/third_party/forked/golang/net.IP (`= net.IP`). The
// alias is written as the type it denotes.
package unimportedalias

import (
	"net"

	"github.com/mit-pdos/perennial/goose/testdata/examples/unimportedalias/dep"
)

func useLoopback() net.IP {
	ip := dep.Loopback()
	return ip
}
