package dep

import "github.com/mit-pdos/perennial/goose/testdata/examples/unimportedalias/dep/internal/inner"

func Loopback() inner.IP {
	return nil
}
