// Copyright 2018 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package fmtsort

import (
	"internal/gomodel"
	"reflect"
)

// MODEL: Sort keeps Go's Type and Kind check, including the panic on an
// invalid Value. On maps gomodel.Stuck stands for the unmodelled map length
// and iteration (reflect.Value.Len and MapRange), even for nil or empty maps.
func Sort(mapValue reflect.Value) SortedMap {
	if mapValue.Type().Kind() != reflect.Map {
		return nil
	}
	gomodel.Stuck()
	panic("unreachable")
}
