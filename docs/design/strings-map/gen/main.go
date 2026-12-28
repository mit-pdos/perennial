// gen prints the vectors of the differential test of the pure functions in the specs of strings.Map,
// strings.ToLower, unicode.ToLower, utf8.AppendRune and utf8.RuneLen against Go: one per line, `op arg result`
// (strings in hex, "-" for the empty string; runes as signed decimals). See ../README.md.
package main

import (
	"bufio"
	"encoding/hex"
	"flag"
	"fmt"
	"math"
	"math/rand"
	"os"
	"strings"
	"unicode"
	"unicode/utf8"
)

// The mappings, by the name check.lean knows them by. None gives a negative rune for a code point, which
// strings.Map's spec leaves out (Go's Map drops such a rune).
var mappings = []struct {
	name string
	f    func(rune) rune
}{
	{"lower", unicode.ToLower},
	{"id", func(r rune) rune { return r }},
	{"succ", func(r rune) rune { return r + 1 }}, // U+D7FF and U+10FFFF: to values that are not code points
	{"x", func(r rune) rune { return 'x' }},
	{"err", func(r rune) rune { return utf8.RuneError }},
	{"fixerr", func(r rune) rune { // changes only U+FFFD
		if r == utf8.RuneError {
			return '?'
		}
		return r
	}},
	{"four", func(r rune) rune { return 0x10348 }},
	{"asciierr", func(r rune) rune { // changes every ASCII rune, and to a three-byte one
		if r < utf8.RuneSelf {
			return 0x2C65
		}
		return r
	}},
}

func enc(s string) string {
	if s == "" {
		return "-"
	}
	return hex.EncodeToString([]byte(s))
}

// The classes the specs distinguish, each alone and next to the others.
var pieces = []string{
	"", "a", "Z", "@", "[", "\x00", "\x7f", // ASCII, around the letters
	"é", "É", "Σ", "ς", "\u00df", "世", "\U00010400", "\U00010428", "\U0010ffff", // multi-byte runes
	"\u0130",           // lower case 'i': two bytes to one
	"\u023A", "\u023E", // lower case U+2C65, U+2C66: two bytes to three
	"\u2126", "\u212A", // lower case omega (three to two), 'k' (three to one)
	"\u1E9E",           // lower case U+00DF: three to two
	"\ufffd",           // a real U+FFFD, width 3
	"\ud7ff", "\ue000", // around the surrogates
	"\x80", "\xbf", "\xc0", "\xc1\x80", "\xf5", "\xff", // never valid
	"\xc3", "\xe4\xb8", "\xf0\x90\x90", // truncated
	"\xe0\x80\x80", "\xf0\x80\x80\x80", // overlong
	"\xed\xa0\x80", "\xed\xbf\xbf", // surrogates
	"\xf4\x90\x80\x80", // above U+10FFFF
}

func main() {
	n := flag.Int("n", 100000, "random strings")
	seed := flag.Int64("seed", 1, "seed")
	flag.Parse()
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()

	str := func(s string) {
		fmt.Fprintf(w, "ToLower %s %s\n", enc(s), enc(strings.ToLower(s)))
		for _, m := range mappings {
			fmt.Fprintf(w, "Map.%s %s %s\n", m.name, enc(s), enc(strings.Map(m.f, s)))
		}
	}
	for _, a := range pieces {
		for _, b := range pieces {
			str(a + b)
			str("aB" + a + "Cd" + b + "eF")
		}
	}
	rnd := rand.New(rand.NewSource(*seed))
	for i := 0; i < *n; i++ {
		var sb strings.Builder
		for k := rnd.Intn(8); k > 0; k-- {
			switch rnd.Intn(4) {
			case 0:
				sb.WriteByte(byte(rnd.Intn(256)))
			case 1:
				sb.WriteByte(byte(rnd.Intn(128)))
			case 2:
				sb.WriteRune(rune(rnd.Intn(unicode.MaxRune + 1)))
			case 3:
				sb.WriteString(pieces[rnd.Intn(len(pieces))])
			}
		}
		str(sb.String())
	}

	run := func(r rune) {
		fmt.Fprintf(w, "unicode.ToLower %d %d\n", r, unicode.ToLower(r))
		fmt.Fprintf(w, "AppendRune %d %s\n", r, enc(string(utf8.AppendRune(nil, r))))
		fmt.Fprintf(w, "RuneLen %d %d\n", r, utf8.RuneLen(r))
	}
	// every code point, and values that are not
	for r := rune(-300); r <= unicode.MaxRune+300; r++ {
		run(r)
	}
	for _, r := range []rune{math.MinInt32, math.MinInt32 + 1, math.MaxInt32, 1 << 21, 1 << 24} {
		run(r)
	}
}
