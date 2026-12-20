# False axioms found and retired

Untrusted documentation: Perennial's own axioms (trust-boundary specs under `Perennial/Proof`)
found false, i.e. refuted by a real Go program that panics while the axiom proves it does not,
with how each was retired. Newest first.

## `strings.Fields.wp_proof` (retired 2026-12-16, etcd-grove#94)

`Perennial/Proof/strings/Fields.lean` axiomatized `strings.Fields(s)` as returning
`splitFields s`, which split at the six ASCII white-space bytes (`'\t' '\n' '\v' '\f' '\r' ' '`)
byte by byte, for every `s`. Its own FIXME said it was wrong on non-ASCII input, and it was: Go's
`Fields` (go1.26.11 `strings.go:384`) falls back to `FieldsFunc(s, unicode.IsSpace)` as soon as a
byte is `>= 0x80`, and `unicode.IsSpace` also holds of U+0085 (NEL), U+00A0 (NBSP) and the
White_Space table's code points above Latin-1 (U+1680, U+2000-U+200A, U+2028, U+2029, U+202F,
U+205F, U+3000), decoded from their UTF-8 bytes. The refuting program:

```go
if len(strings.Fields("a\u00a0b")) != 1 { panic("two fields") }
```

panics in Go (`strings.Fields("a\u00a0b")` is `["a" "b"]`; measured with go1.26.11, as are
`"a\u0085b"` and `"a\u3000b c"`), and the axiom proved it does not (one field `"a\xc2\xa0b"`).

Retired by proof: `Fields` and `FieldsFunc` are translated with their bodies, and so are
`unicode.IsSpace` and its callees (`isExcludingLatin`, `is16`, `is32`, `linearMax`, the table
`White_Space` = `_White_Space`); `strings.Fields.wp_proof` is a theorem over the specs of
`FieldsFunc` and `IsSpace`. `splitFields` is restated as `fieldsFunc unicode.isSpace` (the fields
between runs of White_Space runes, as a range loop decodes them: an invalid byte is U+FFFD, not a
space); the old byte-wise model is `splitFieldsAscii`, equal to it on ASCII strings
(`splitFields_ascii`), which the ASCII fast path's proof uses. The spec's statement is unchanged
but for its capacity, now `ownSliceCap GoString` (the result is a `[]string`; it said `w8`).
