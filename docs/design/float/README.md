# Float evidence and differential test

- `float_test.go` (`go test ./docs/design/float`): Go facts behind the float rules (negation
  flips the sign bit of every value, float-to-integer conversions do not panic and truncate in range, the sign
  facts of `Perennial/Golang/Theory/Float.lean`).
- `gen/` and `check.lean`: the differential test of the IEEE 754 definitions
  (`Perennial/Golang/Defn/Float.lean`) against Go. `gen` prints vectors computed by Go, one
  per line (`op a [b] result`, bits in hex): all pairs of float64/float32 edge cases (±0,
  subnormals, min/max normal, ±∞, quiet/signaling/negative NaNs, 1 ± ulp, 2^53, rounding
  halfway points of float32), special integers, and `-n` random cases per group (uniform bits;
  sparse significands, which make exact ties; nearby exponents, for cancellation; tiny values,
  for subnormal results; integers of 53–64 bits for conversions). `check.lean` evaluates the
  Lean definitions on them and checks that Go's bits encode the value Lean computes
  (`Format.encodes`: its unique bit pattern, or any NaN if the value is NaN, since the
  semantics allows any NaN), so Lean must predict a NaN exactly when Go produces one.

Operations: float64 and float32 `+ - * / <= ==` and unary `-`, float64 `<` (as the semantics
encodes it, `Leb && !Eq`), `float32(x)` of a float64, `float64(n)` of int64, uint64, int32
and uint32, and `T(x)` of a float64 or float32 for each of the 11 integer types (`f64toT`, `f32toT`:
compared when the truncation of `x` fits `T`, counted as arbitrary otherwise, for NaN, `±∞` and out
of range, where the semantics allows any value). The conversions' vectors come after the others,
from a random source of their own, so the earlier vectors of a seed are unchanged.

Run (from the repository root, after `lake build Perennial.Golang.Defn.Float`):

```sh
go run ./docs/design/float/gen -n 250000 -seed 7 > /tmp/vectors.txt
lake env lean --run docs/design/float/check.lean /tmp/vectors.txt
```

`check.lean` prints the count per operation and `N vectors, 0 mismatches`, and exits non-zero
on a mismatch (printing the first 20). It checks about 30,000 vectors per second (interpreted).

Results (go1.27.3 linux/amd64): seed 7, `-n 250000`: 5,048,260 vectors, 0 mismatches; seed 8,
`-n 1000000`: 20,048,260 vectors, 0 mismatches (before the conversions' vectors). With them
(2026-12-09), seed 7, `-n 250000`: 10,553,034 vectors, of which 5,504,774 conversions (2,868,815
arbitrary, 2,635,959 compared), 0 mismatches.
