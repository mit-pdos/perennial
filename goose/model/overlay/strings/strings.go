// The Go models of strings.Split, IndexRune and EqualFold
// (Perennial/Code/strings.toml, [model]), spliced into strings.go in place of
// the real declarations.

package strings

import (
	"internal/gomodel"
	"unicode"
	"unicode/utf8"
)

// MODEL: Split(s, sep) is the substrings of s between the occurrences of sep
// (found left to right, not overlapping), as Go's genSplit(s, sep, 0, -1)
// computes them. The model finds the occurrences by testing HasPrefix at each
// position, where Go's genSplit counts them with Count and finds them with
// Index. Goose translates the real Split, but at len(s) = 2^63-1 (a string gc
// cannot hold) genSplit's len(s)+1 overflows and it panics, so its spec would
// need a bound on len(s) that Split's spec does not have
// (Perennial/Code/strings.toml). The model returns the same fields as
// genSplit wherever genSplit does not panic, and there only: building such a
// string needs an allocation gc refuses, which the semantics allows
// (docs/KNOWN_LIMITATIONS.md, "No limit on allocation size"). For an empty
// sep, Go splits s into its UTF-8 sequences (explode); the model is stuck
// there, so every spec of Split requires sep to be non-empty.
func Split(s, sep string) []string {
	if len(sep) == 0 {
		gomodel.Stuck()
	}
	var a []string
	var field string
	rest := s
	for len(rest) > 0 {
		if HasPrefix(rest, sep) {
			a = append(a, field)
			field = ""
			rest = rest[len(sep):]
			continue
		}
		field += rest[:1]
		rest = rest[1:]
	}
	return append(a, field)
}

// MODEL: IndexRune(s, r) is the index of the first instance of the Unicode
// code point r in s, or -1. The first three cases are Go's, verbatim: an ASCII
// r is searched for as a byte, utf8.RuneError as the first rune a range loop
// over s decodes to RuneError (an invalid UTF-8 sequence, or U+FFFD itself),
// and an invalid r is in no string. Go's last case, a valid non-ASCII r, uses
// goto, which goose does not translate: it searches for the last byte of
// rs := string(r) with IndexByte, compares the bytes before it, and after
// bytealg.Cutover failed candidates hands the rest of s to
// bytealg.IndexString(s[i-last:], rs); each step skips only positions where rs
// does not start, so it returns the first index of rs in s, or -1. The model
// computes that with Index(s, string(r)) (stringslite.Index, whose search
// ends in the same bytealg.IndexString).
func IndexRune(s string, r rune) int {
	switch {
	case 0 <= r && r < utf8.RuneSelf:
		return IndexByte(s, byte(r))
	case r == utf8.RuneError:
		for i, r := range s {
			if r == utf8.RuneError {
				return i
			}
		}
		return -1
	case !utf8.ValidRune(r):
		return -1
	default:
		return Index(s, string(r))
	}
}

// MODEL: EqualFold(s, t) is go1.26.11's, verbatim but for its goto: goose takes
// no `goto`; this model replaces it with a flag and `break`. The ASCII loop's
// `goto hasUnicode` jumps out of the loop and past `return len(s) == len(t)`;
// here a `break` sets hasUnicode, and that return is taken only when
// hasUnicode is unset. Like the goto, the break skips the loop's i++, so the
// code after it sees the same i, s and t. Evidence:
// goose/model/overlaytests/equalfold_test.go (the same checks pass on the real
// EqualFold and on this model) and strings' own TestEqualFold under the
// overlay (etc/model-tests.sh).
func EqualFold(s, t string) bool {
	// ASCII fast path
	i := 0
	hasUnicode := false
	for n := min(len(s), len(t)); i < n; i++ {
		sr := s[i]
		tr := t[i]
		if sr|tr >= utf8.RuneSelf {
			hasUnicode = true
			break
		}

		// Easy case.
		if tr == sr {
			continue
		}

		// Make sr < tr to simplify what follows.
		if tr < sr {
			tr, sr = sr, tr
		}
		// ASCII only, sr/tr must be upper/lower case
		if 'A' <= sr && sr <= 'Z' && tr == sr+'a'-'A' {
			continue
		}
		return false
	}
	if !hasUnicode {
		// Check if we've exhausted both strings.
		return len(s) == len(t)
	}

	s = s[i:]
	t = t[i:]
	for _, sr := range s {
		// If t is exhausted the strings are not equal.
		if len(t) == 0 {
			return false
		}

		// Extract first rune from second string.
		tr, size := utf8.DecodeRuneInString(t)
		t = t[size:]

		// If they match, keep going; if not, return false.

		// Easy case.
		if tr == sr {
			continue
		}

		// Make sr < tr to simplify what follows.
		if tr < sr {
			tr, sr = sr, tr
		}
		// Fast check for ASCII.
		if tr < utf8.RuneSelf {
			// ASCII only, sr/tr must be upper/lower case
			if 'A' <= sr && sr <= 'Z' && tr == sr+'a'-'A' {
				continue
			}
			return false
		}

		// General case. SimpleFold(x) returns the next equivalent rune > x
		// or wraps around to smaller values.
		r := unicode.SimpleFold(sr)
		for r != sr && r < tr {
			r = unicode.SimpleFold(r)
		}
		if r == tr {
			continue
		}
		return false
	}

	// First string is empty, so check if the second one is also empty.
	return len(t) == 0
}
