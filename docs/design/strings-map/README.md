# Differential test of `strings.Map`'s and `strings.ToLower`'s specs

The specs of `strings.Map`, `strings.ToLower`, `unicode.ToLower`, `utf8.AppendRune` and `utf8.RuneLen` say what Go
returns with the pure functions `strings.mapRunes`, `unicode.toLower` and `go.runeString`. The specs are proved of
the translated code; this test compares the same Lean definitions with the real functions, so it also covers the
translation and the semantics below it (Go's range loop over a string, the case tables).

`gen/` prints vectors computed by Go, one per line (`op arg result`; strings in hex, runes in decimal):

- `ToLower`, and `Map` with eight mappings (lower case, the identity, the next rune, constants of one, three and four
  bytes, one that changes only `U+FFFD`, one that changes only ASCII), on: the empty string; ASCII; runes of two, three and
  four bytes; runes whose lower case is shorter (`U+0130` to `i`, `U+212A` to `k`) or longer (`U+023A` to `U+2C65`); a real
  `U+FFFD` (width 3); and invalid bytes (each becomes `U+FFFD`): stray, truncated, overlong, surrogate and above
  `U+10FFFF`. All pairs of 39 such pieces, alone and between ASCII letters, then `-n` random strings.
- `unicode.ToLower`, `AppendRune` and `RuneLen` on every code point, and on values that are none (negative, surrogates,
  above `U+10FFFF`).

`check.lean` evaluates the Lean definitions on them, prints the count per operation and `N vectors, 0 mismatches`, and exits
non-zero on a mismatch. No mapping gives a negative rune: Go's `Map` drops such a rune, which `Map`'s spec does not cover.

Run from the repository root with the pinned Go (the case tables are the toolchain's), after `lake build
Perennial.Spec.strings.Map Perennial.Spec.strings.ToLower Perennial.Spec.unicode.ToLower
Perennial.Spec.unicode.utf8.RuneLen`:

```sh
GOTOOLCHAIN=go1.26.11 go run ./docs/design/strings-map/gen -n 100000 -seed 1 > /tmp/vectors.txt
lake env lean --run docs/design/strings-map/check.lean /tmp/vectors.txt
```

Results (go1.26.11, `-n 100000 -seed 1`): 4,271,529 vectors, 0 mismatches (103,042 for `ToLower` and for each of the eight
mappings of `Map`; 1,114,717 each for `unicode.ToLower`, `AppendRune` and `RuneLen`).
