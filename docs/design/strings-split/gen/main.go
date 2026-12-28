// gen prints the vectors of the differential test of the pure functions in the specs of strings.Split and
// strings.SplitN against Go: one per line, `op s sep n result` (strings in hex, "-" for the empty string; the
// result's pieces separated by commas, "nil" for a nil slice and "none" for an empty one). It also checks that
// Split(s, sep) and SplitN(s, sep, -1) agree. See ../README.md.
package main

import (
	"bufio"
	"encoding/hex"
	"flag"
	"fmt"
	"math/rand"
	"os"
	"slices"
	"strings"
)

func enc(s string) string {
	if s == "" {
		return "-"
	}
	return hex.EncodeToString([]byte(s))
}

func encAll(a []string) string {
	if a == nil {
		return "nil"
	}
	if len(a) == 0 {
		return "none"
	}
	out := make([]string, len(a))
	for i, s := range a {
		out[i] = enc(s)
	}
	return strings.Join(out, ",")
}

// Pieces of strings and separators: overlapping occurrences ("aa" in "aaa", "aba" in "ababa"), multi-byte runes
// and parts of them, a real U+FFFD, invalid bytes.
var pieces = []string{
	"", "a", "b", "aa", "ab", "ba", "aba", "abab", "aaaa", ",", ",,", "\x00",
	"é", "\xc3", "\xa9", "世", "\xe4\xb8", "\x96", "\U00010400", "\xf0\x90", "\ufffd",
	"\x80", "\xff", "\xc0\x80", "\xed\xa0\x80", "\xf4\x90\x80\x80",
}

func main() {
	n := flag.Int("n", 100000, "random strings")
	seed := flag.Int64("seed", 1, "seed")
	flag.Parse()
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()

	run := func(s, sep string) {
		all := strings.Split(s, sep)
		if minus := strings.SplitN(s, sep, -1); !slices.Equal(all, minus) || (all == nil) != (minus == nil) {
			w.Flush()
			fmt.Fprintf(os.Stderr, "Split(%q, %q) = %q, SplitN(-1) = %q\n", s, sep, all, minus)
			os.Exit(1)
		}
		fmt.Fprintf(w, "Split %s %s -1 %s\n", enc(s), enc(sep), encAll(all))
		k := len(all)
		for _, m := range []int{-7, -1, 0, 1, 2, k - 1, k, k + 1, len(s) + 2} {
			fmt.Fprintf(w, "SplitN %s %s %d %s\n", enc(s), enc(sep), m, encAll(strings.SplitN(s, sep, m)))
		}
	}
	for _, sep := range pieces {
		for _, a := range pieces {
			for _, b := range pieces {
				run(a+b, sep)
			}
			run(sep+a, sep)
			run(a+sep, sep)
			run(sep+a+sep, sep)
			run(a+sep+sep+a, sep)
			run(sep, sep+a) // the separator longer than the string
		}
	}
	rnd := rand.New(rand.NewSource(*seed))
	str := func(k int) string {
		var sb strings.Builder
		for ; k > 0; k-- {
			switch rnd.Intn(4) {
			case 0:
				sb.WriteByte(byte(rnd.Intn(256)))
			case 1:
				sb.WriteByte("ab"[rnd.Intn(2)])
			default:
				sb.WriteString(pieces[rnd.Intn(len(pieces))])
			}
		}
		return sb.String()
	}
	for i := 0; i < *n; i++ {
		s := str(rnd.Intn(10))
		sep := str(rnd.Intn(3))
		if rnd.Intn(2) == 0 && s != "" { // a separator that occurs
			j := rnd.Intn(len(s))
			sep = s[j : j+rnd.Intn(min(len(s)-j, 3)+1)]
		}
		run(s, sep)
	}
}
