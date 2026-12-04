package overlaytests

import (
	"math/rand"
	"strings"
	"testing"
	"unicode"
	"unicode/utf8"
)

// EqualFold's model (goose/model/overlay/strings) is go1.26.11's with its goto
// rewritten as a flagged break. These tests compare strings.EqualFold (the real
// one under go test ./..., the model under etc/model-tests.sh's overlay) with
// realEqualFold, go1.26.11's strings.go verbatim (goto included), and with
// foldSpec, the statement of EqualFold's Lean spec (strings.equalFold).

// realEqualFold is go1.26.11's strings.EqualFold, verbatim.
func realEqualFold(s, t string) bool {
	// ASCII fast path
	i := 0
	for n := min(len(s), len(t)); i < n; i++ {
		sr := s[i]
		tr := t[i]
		if sr|tr >= utf8.RuneSelf {
			goto hasUnicode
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
	// Check if we've exhausted both strings.
	return len(s) == len(t)

hasUnicode:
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

// foldSpec: s and t, decoded as a range loop decodes them (an invalid byte is
// utf8.RuneError), have as many runes, and each rune of s is in the SimpleFold
// orbit of the rune of t at its position.
func foldSpec(s, t string) bool {
	rs, rt := []rune(s), []rune(t)
	if len(rs) != len(rt) {
		return false
	}
	for k, a := range rs {
		b := rt[k]
		r := a
		for r != b {
			r = unicode.SimpleFold(r)
			if r == a {
				return false
			}
		}
	}
	return true
}

func checkFold(t *testing.T, s, u string) {
	t.Helper()
	got := strings.EqualFold(s, u)
	if want := realEqualFold(s, u); got != want {
		t.Fatalf("EqualFold(%q, %q) = %v, go1.26.11's code says %v", s, u, got, want)
	}
	if want := foldSpec(s, u); got != want {
		t.Fatalf("EqualFold(%q, %q) = %v, the spec says %v", s, u, got, want)
	}
}

// Every rune against each rune of its SimpleFold orbit (the 4-cycles k K K
// and s S ſ among them) and its neighbours, alone, after an ASCII prefix
// (the fast path, then the Unicode loop) and before an ASCII suffix.
func TestEqualFoldEveryRune(t *testing.T) {
	for a := rune(0); a <= unicode.MaxRune+1; a++ {
		bs := []rune{a, a - 1, a + 1}
		for r := unicode.SimpleFold(a); r != a; r = unicode.SimpleFold(r) {
			bs = append(bs, r, r+1)
		}
		sa := string(a)
		for _, b := range bs {
			sb := string(b)
			checkFold(t, sa, sb)
			checkFold(t, "xY"+sa, "Xy"+sb)
			checkFold(t, sa+"Q", sb+"q")
			checkFold(t, sa, sb+"a")
		}
	}
}

// Every pair of strings of at most two bytes over an alphabet of ASCII case
// boundaries, folding letters, UTF-8 lead and continuation bytes and bytes
// never valid in UTF-8.
func TestEqualFoldShortBytes(t *testing.T) {
	alpha := []byte{'@', 'A', 'K', 'S', 'Z', '[', '`', 'a', 'k', 's', 'z', '{', '0', 0x7F,
		0x80, 0x84, 0xAA, 0xBF, 0xC0, 0xC2, 0xC5, 0xE2, 0xF0, 0xFF}
	var strs []string
	strs = append(strs, "")
	for _, x := range alpha {
		strs = append(strs, string([]byte{x}))
		for _, y := range alpha {
			strs = append(strs, string([]byte{x, y}))
		}
	}
	for _, s := range strs {
		for _, u := range strs {
			checkFold(t, s, u)
		}
	}
}

var foldPool = []string{"", "a", "A", "k", "K", "K", "s", "S", "ſ", "ß", "ẞ",
	"å", "Å", "Å", "θ", "ϴ", "Θ", "ϑ", "İ", "i", "I", "ı",
	"\U00010400", "\U00010428", "\U0001f600", "�", "\xff", "\xc0", "\xe2\x84", "\xed\xa0\x80",
	"\xf4\x90\x80\x80", "\x80", "z", "Z", "1", "{"}

// Random strings over runes with non-trivial orbits and invalid UTF-8, some
// long (past the ASCII fast path), t often a case change of s.
func TestEqualFoldRandom(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for it := 0; it < 300000; it++ {
		var b1, b2 strings.Builder
		k1, k2 := r.Intn(6), r.Intn(6)
		if it%10 == 0 {
			k1, k2 = 20+r.Intn(20), 20+r.Intn(20)
		}
		for j := 0; j < k1; j++ {
			b1.WriteString(foldPool[r.Intn(len(foldPool))])
		}
		for j := 0; j < k2; j++ {
			b2.WriteString(foldPool[r.Intn(len(foldPool))])
		}
		s, u := b1.String(), b2.String()
		switch r.Intn(4) {
		case 0:
			u = strings.ToUpper(s)
		case 1:
			u = strings.ToLower(s)
		case 2:
			u = strings.Repeat("aB", r.Intn(20)) + s
			s = strings.Repeat("Ab", r.Intn(20)) + s
		}
		checkFold(t, s, u)
		bs := make([]byte, r.Intn(8))
		r.Read(bs)
		bt := make([]byte, r.Intn(8))
		r.Read(bt)
		checkFold(t, string(bs), string(bt))
	}
}

// go test -fuzz=FuzzEqualFold explores further; go test runs the seeds.
func FuzzEqualFold(f *testing.F) {
	for _, s := range foldPool {
		f.Add(s, strings.ToUpper(s))
	}
	f.Add("helloK", "HELLOk")
	f.Add("\xff\xfe", "��")
	f.Fuzz(func(t *testing.T, s, u string) {
		checkFold(t, s, u)
	})
}
