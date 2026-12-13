// Regression test for a package whose last path component is in glang's
// primedNames (e.g. "list"): initialize' must emit the unprimed pkg_id.
package list

import "sync/atomic"

var count atomic.Uint64

func init() {
	count.Store(1)
}

func list() uint64 {
	return count.Load()
}
