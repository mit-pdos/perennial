# Differential test of `strings.Split`'s and `strings.SplitN`'s specs

The specs of `strings.Split` and `strings.SplitN` say what Go returns with the pure functions `strings.split` and
`strings.splitN`. They are proved of the translated code; this test compares the same Lean definitions with the real
functions, so it also covers the translation and the semantics below it.

`gen/` prints vectors computed by Go, one per line (`op s sep n result`, strings in hex): `Split(s, sep)`, and
`SplitN(s, sep, n)` for `n` negative, 0, 1, 2, one below, at and one above the number of pieces, and larger than the
string. It stops with an error if `Split(s, sep)` and `SplitN(s, sep, -1)` differ. The strings and separators: the empty
string and the empty separator; separators that overlap themselves (`aa` in `aaaa`, `aba` in `abab`), equal the string,
are longer than it, or are at its start, its end or twice in a row; runes of two to four bytes and parts of them, a real
`U+FFFD` and invalid bytes, also split by the empty separator; then `-n` random pairs, half of them with a separator
taken from the string.

`check.lean` evaluates the Lean definitions on them, prints the counts and `N vectors, 0 mismatches`, and exits non-zero on
a mismatch. `Split`'s spec is for a non-empty separator; a `Split` vector with an empty one is compared with
`strings.splitN` at `-1` only. A nil result is expected exactly at `n = 0`.

Run from the repository root with the pinned Go, after `lake build Perennial.Spec.strings.Split
Perennial.Spec.strings.SplitN`:

```sh
GOTOOLCHAIN=go1.26.11 go run ./docs/design/strings-split/gen -n 100000 -seed 1 > /tmp/vectors.txt
lake env lean --run docs/design/strings-split/check.lean /tmp/vectors.txt
```

Results (go1.26.11, `-n 100000 -seed 1`): 1,209,560 vectors, 0 mismatches (120,956 for
`Split`, 1,088,604 for `SplitN`; 338,130 of them with an empty separator).
