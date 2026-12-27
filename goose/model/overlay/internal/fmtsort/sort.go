// Copyright 2018 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package fmtsort

import (
	"reflect"
	"slices"
)

// MODEL: the keys and values are reflect.MapEntries's, one range over the map,
// where real iterates with mapValue.MapRange(); the rest is Go's text.
func Sort(mapValue reflect.Value) SortedMap {
	if mapValue.Type().Kind() != reflect.Map {
		return nil
	}
	// Note: this code is arranged to not panic even in the presence
	// of a concurrent map update. The runtime is responsible for
	// yelling loudly if that happens. See issue 33275.
	n := mapValue.Len()
	sorted := make(SortedMap, 0, n)
	keys, values := reflect.MapEntries(mapValue)
	for i := range keys {
		sorted = append(sorted, KeyValue{keys[i], values[i]})
	}
	slices.SortStableFunc(sorted, func(a, b KeyValue) int {
		return compare(a.Key, b.Key)
	})
	return sorted
}
