// Code generated from goose/model/overlay/fmt/printmodel.go by model_copy_test.go; DO NOT EDIT.

// The model printer of fmt (Perennial/Code/fmt.toml, [model]): additions that the models of
// errorf, Fprintf, printfFormat (Printf's) and pp.doPrint (print.go of this directory) call in place of Go's
// printer for the formatting the real print path is stuck on. Translated like the rest of fmt;
// they carry no claim of their own: the claims are the MODEL: comments of the replaced
// declarations, which call them. goose/model/fmt/model_test.go is this file rewritten for the
// differential tests (goose/model/fmt/model_copy_test.go checks the rewrite).

package fmt_test

import (
	"errors"
)

// kindIs[T](x): whether x's dynamic type has T's underlying type. A primitive stub (fmt.toml,
// trusted), as underlyingAs is: its GooseLang model is the second result of TypeAssertUnderlying2 T
// (Perennial/TrustedCode/fmt.lean), and this body, for gc builds, is underlyingAs's second result.
// (It is not translated from this body: a translation binds underlyingAs's first result, the value
// x holds, which the logic cannot step past for an arbitrary argument, as nothing says that value
// is not a panic value; isIntKind and isStrKind ask kindIs of any argument.)
func kindIs[T any](x any) bool {
	_, ok := underlyingAs[T](x)
	return ok
}

func intVerb(format string, i int) (int, int, bool) {
	if i+1 < len(format) && (format[i+1] == 'd' || format[i+1] == 'v') {
		return 0, i + 2, true
	}
	if i+1 < len(format) && format[i+1] == '0' {
		j := i + 2
		var width int
		for j < len(format) && '0' <= format[j] && format[j] <= '9' && width <= 1000000 {
			width = width*10 + int(format[j]-'0')
			j++
		}
		if j > i+2 && j < len(format) && format[j] == 'd' && width <= 1000000 {
			return width, j + 1, true
		}
	}
	return 0, 0, false
}

func intArg(x any) (bool, uint64, bool) {
	var n int64
	if v, ok := x.(int); ok {
		n = int64(v)
	} else if v, ok := x.(int64); ok {
		n = v
	} else if v, ok := x.(int32); ok {
		n = int64(v)
	} else if v, ok := x.(int16); ok {
		n = int64(v)
	} else if v, ok := x.(int8); ok {
		n = int64(v)
	} else if v, ok := x.(uint); ok {
		return false, uint64(v), true
	} else if v, ok := x.(uint64); ok {
		return false, v, true
	} else if v, ok := x.(uint32); ok {
		return false, uint64(v), true
	} else if v, ok := x.(uint16); ok {
		return false, uint64(v), true
	} else if v, ok := x.(uint8); ok {
		return false, uint64(v), true
	} else {
		return false, 0, false
	}
	if n < 0 {
		return true, uint64(-n), true
	}
	return false, uint64(n), true
}

func namedIntArg(x any) (bool, uint64, bool) {
	if _, ok := x.(interface{ Format(State, rune) }); ok {
		return false, 0, false
	}
	if _, ok := x.(interface{ String() string }); ok {
		return false, 0, false
	}
	if _, ok := x.(error); ok {
		return false, 0, false
	}
	var n int64
	if v, ok := underlyingAs[int](x); ok {
		n = int64(v)
	} else if v, ok := underlyingAs[int64](x); ok {
		n = v
	} else if v, ok := underlyingAs[int32](x); ok {
		n = int64(v)
	} else if v, ok := underlyingAs[int16](x); ok {
		n = int64(v)
	} else if v, ok := underlyingAs[int8](x); ok {
		n = int64(v)
	} else if v, ok := underlyingAs[uint](x); ok {
		return false, uint64(v), true
	} else if v, ok := underlyingAs[uint64](x); ok {
		return false, v, true
	} else if v, ok := underlyingAs[uint32](x); ok {
		return false, uint64(v), true
	} else if v, ok := underlyingAs[uint16](x); ok {
		return false, uint64(v), true
	} else if v, ok := underlyingAs[uint8](x); ok {
		return false, uint64(v), true
	} else {
		return false, 0, false
	}
	if n < 0 {
		return true, uint64(-n), true
	}
	return false, uint64(n), true
}

func anyIntArg(x any) (bool, uint64, bool) {
	neg, mag, ok := intArg(x)
	if ok {
		return neg, mag, true
	}
	return namedIntArg(x)
}

func formatInt(neg bool, mag uint64, width int) string {
	var digits string
	for {
		digits = string([]byte{byte(mag%10) + '0'}) + digits
		mag = mag / 10
		if mag == 0 {
			break
		}
	}
	if neg {
		width--
	}
	for len(digits) < width {
		digits = "0" + digits
	}
	if neg {
		return "-" + digits
	}
	return digits
}

// hexVerb: at format[i], a '%': the hexadecimal directive that follows, %x or %X, or %0Nx or
// %0NX with a width N of one or more digits, at most 10^6 (as intVerb reads %0Nd): its width (0
// for none), whether its digits are upper-case (%X), and the index after it.
func hexVerb(format string, i int) (int, bool, int, bool) {
	if i+1 < len(format) && (format[i+1] == 'x' || format[i+1] == 'X') {
		return 0, format[i+1] == 'X', i + 2, true
	}
	if i+1 < len(format) && format[i+1] == '0' {
		j := i + 2
		var width int
		for j < len(format) && '0' <= format[j] && format[j] <= '9' && width <= 1000000 {
			width = width*10 + int(format[j]-'0')
			j++
		}
		if j > i+2 && j < len(format) && (format[j] == 'x' || format[j] == 'X') && width <= 1000000 {
			return width, format[j] == 'X', j + 1, true
		}
	}
	return 0, false, 0, false
}

// formatHex: the hexadecimal of the integer of sign neg and magnitude mag, its digits upper-case
// if upper, zero-padded to width as fmtInteger pads it (the sign counted in the width, before the
// zeros), as formatInt pads the decimal.
func formatHex(neg bool, mag uint64, width int, upper bool) string {
	var digits string
	for {
		d := hexNibble(byte(mag%16), upper)
		digits = string([]byte{d}) + digits
		mag = mag / 16
		if mag == 0 {
			break
		}
	}
	if neg {
		width--
	}
	for len(digits) < width {
		digits = "0" + digits
	}
	if neg {
		return "-" + digits
	}
	return digits
}

func strArg(x any) (string, bool) {
	if _, ok := x.(interface{ Format(State, rune) }); ok {
		return "", false
	}
	if _, ok := x.(interface{ String() string }); ok {
		return "", false
	}
	if _, ok := x.(error); ok {
		return "", false
	}
	return underlyingAs[string](x)
}

func formatArg(format string, i int, x any) (string, int, bool) {
	if i+1 < len(format) && format[i+1] == 's' {
		s, ok := strArg(x)
		return s, i + 2, ok
	}
	if i+1 < len(format) && format[i+1] == 'v' {
		if s, ok := strArg(x); ok {
			return s, i + 2, true
		}
	}
	if hw, upper, hnext, hok := hexVerb(format, i); hok {
		neg, mag, ok := anyIntArg(x)
		if !ok {
			return "", 0, false
		}
		return formatHex(neg, mag, hw, upper), hnext, true
	}
	width, next, ok := intVerb(format, i)
	if !ok {
		return "", 0, false
	}
	neg, mag, ok2 := anyIntArg(x)
	if !ok2 {
		return "", 0, false
	}
	return formatInt(neg, mag, width), next, true
}

// hexNibble: the hexadecimal digit of d (below 16), lowercase or uppercase.
func hexNibble(d byte, upper bool) byte {
	if d < 10 {
		return '0' + d
	}
	if upper {
		return 'A' + (d - 10)
	}
	return 'a' + (d - 10)
}

// quoteByte: the byte c as strconv.Quote writes it inside the quotes, for c below 0x80: \" and
// \\, the bytes from 0x20 to 0x7E themselves, the escapes \a \b \f \n \r \t \v, and \xNN for the
// other control bytes and 0x7F. (Of a byte from 0x80 it gives \xNN too; quoteBytes never asks.)
func quoteByte(c byte) string {
	if c == '"' || c == '\\' {
		return string([]byte{'\\', c})
	}
	if 0x20 <= c && c <= 0x7e {
		return string([]byte{c})
	}
	if c == '\a' {
		return `\a`
	}
	if c == '\b' {
		return `\b`
	}
	if c == '\f' {
		return `\f`
	}
	if c == '\n' {
		return `\n`
	}
	if c == '\r' {
		return `\r`
	}
	if c == '\t' {
		return `\t`
	}
	if c == '\v' {
		return `\v`
	}
	return string([]byte{'\\', 'x', hexNibble(c/16, false), hexNibble(c%16, false)})
}

// quoteBytes: strconv.Quote(string(b)), as fmtQ prints %q of b without flags, width or
// precision, when every byte of b is ASCII (below 0x80): there strconv's escaping depends on no
// table (IsPrint is true exactly from 0x20 to 0x7E). ok is false when a byte is not ASCII, where
// strconv decodes UTF-8 and consults its printable-rune tables.
func quoteBytes(b []byte) (string, bool) {
	out := "\""
	for _, c := range b {
		if c >= 0x80 {
			return "", false
		}
		out += quoteByte(c)
	}
	return out + "\"", true
}

// writeDecBytes: %v and %d of v, appended to b as fmtBytes appends them: '[', then for each byte a
// space unless it is the first and its decimal, then ']', each with an append of its own.
func writeDecBytes(b *buffer, v []byte) {
	b.writeByte('[')
	for k, c := range v {
		if k > 0 {
			b.writeByte(' ')
		}
		b.writeString(formatInt(false, uint64(c), 0))
	}
	b.writeByte(']')
}

// writeHexBytes: %x (upper false) and %X of v, appended to b as fmtSbx appends them: two hexadecimal
// digits a byte, those of each byte with one append.
func writeHexBytes(b *buffer, v []byte, upper bool) {
	for _, c := range v {
		b.writeString(string([]byte{hexNibble(c/16, upper), hexNibble(c%16, upper)}))
	}
}

// writeStrings: %v and %s of ss, appended to b as printValue appends a []string: '[', then for each
// element a space unless it is the first and the element (fmtS, the string itself), then ']', each
// with an append of its own.
func writeStrings(b *buffer, ss []string) {
	b.writeByte('[')
	for k, s := range ss {
		if k > 0 {
			b.writeByte(' ')
		}
		b.writeString(s)
	}
	b.writeByte(']')
}

// readStrings reads the elements of ss.
func readStrings(ss []string) {
	for _, s := range ss {
		_ = s
	}
}

// writeSlice: at format[i], a '%': if the argument x is of type []byte or []string and the
// directive is one of those below, appends its output to b, in the pieces Go's printer appends, and
// returns the index after the directive and true; otherwise it appends nothing. Of a []byte, as Go's
// fmtBytes prints it, if the directive is %s, %v, %d, %x, %X or %q, without flags, width or
// precision (%s and %q with one append; %q only of ASCII bytes, quoteBytes). Of a []string, as
// printValue prints it (no method of a []string or a string to call), if the directive is %s or %v
// without flags, width or precision. It reads every byte or element of x then, as Go does, and
// nothing otherwise.
func writeSlice(b *buffer, format string, i int, x any) (int, bool) {
	if i+1 >= len(format) {
		return 0, false
	}
	verb := format[i+1]
	if verb != 's' && verb != 'v' && verb != 'd' && verb != 'x' && verb != 'X' && verb != 'q' {
		return 0, false
	}
	if ss, ok := x.([]string); ok {
		if verb == 's' || verb == 'v' {
			writeStrings(b, ss)
			return i + 2, true
		}
		return 0, false
	}
	v, ok := x.([]byte)
	if !ok {
		return 0, false
	}
	if verb == 's' {
		b.writeString(string(v))
		return i + 2, true
	}
	if verb == 'v' || verb == 'd' {
		writeDecBytes(b, v)
		return i + 2, true
	}
	if verb == 'x' || verb == 'X' {
		writeHexBytes(b, v, verb == 'X')
		return i + 2, true
	}
	s, ok := quoteBytes(v)
	if !ok {
		return 0, false
	}
	b.writeString(s)
	return i + 2, true
}

// isBasic: whether x's dynamic type is one of the predeclared types that printArg formats by its
// type switch, without handleMethods (bool, the integer types, uintptr, float32, float64, string;
// not complex64, complex128 or []byte, which the model does not follow, nor reflect.Value, which
// printArg unwraps: visitArg is stuck on a Stringer with a CanInterface() bool method, as it has).
func isBasic(x any) bool {
	switch x.(type) {
	case bool, int, int8, int16, int32, int64, uint, uint8, uint16, uint32, uint64, uintptr,
		float32, float64, string:
		return true
	}
	return false
}

// isIntKind: whether x's dynamic type has an integer kind (one of Go's ten integer types as its
// underlying type; not uintptr).
func isIntKind(x any) bool {
	return kindIs[int](x) || kindIs[int64](x) || kindIs[int32](x) || kindIs[int16](x) ||
		kindIs[int8](x) || kindIs[uint](x) || kindIs[uint64](x) || kindIs[uint32](x) ||
		kindIs[uint16](x) || kindIs[uint8](x)
}

// isStrKind: whether x's dynamic type has kind String.
func isStrKind(x any) bool {
	return kindIs[string](x)
}

// hasFmtMethod: whether x implements one of the interfaces handleMethods consults (Formatter,
// GoStringer, error, Stringer).
func hasFmtMethod(x any) bool {
	if _, ok := x.(interface{ Format(State, rune) }); ok {
		return true
	}
	if _, ok := x.(interface{ GoString() string }); ok {
		return true
	}
	if _, ok := x.(error); ok {
		return true
	}
	if _, ok := x.(interface{ String() string }); ok {
		return true
	}
	return false
}

// inert: whether Go formats x, under any directive, without calling any of its methods or reading
// memory: nil, a predeclared basic type, or a type of integer or string kind that implements none
// of handleMethods' interfaces.
func inert(x any) bool {
	if x == nil {
		return true
	}
	if isBasic(x) {
		return true
	}
	if hasFmtMethod(x) {
		return false
	}
	if isStrKind(x) {
		return true
	}
	return isIntKind(x)
}

// allInert: whether every argument is inert.
func allInert(a []any) bool {
	for _, x := range a {
		if !inert(x) {
			return false
		}
	}
	return true
}

// parseDirective reads the directive whose bytes start at format[i], after its '%', as doPrintf
// does: flags among '#', '0', '+', '-', ' '; a decimal width; '.' and a decimal precision (only if
// a byte follows the '.'); the verb. It returns the verb (as an int; -1 if the format ends first,
// Go's %!(NOVERB)), whether the directive is %#v or %#w (Go's sharpV), and the index after it.
// ok is false where the model does not follow Go: a '*' width or precision, an argument index
// '[', or a width or precision of more than 7 digits.
func parseDirective(format string, i int) (int, bool, int, bool) {
	var sharp bool
	var phase int // 0: flags, 1: width, 2: precision
	var n int     // digits read of the width or precision
	for i < len(format) {
		c := format[i]
		if phase == 0 && c == '#' {
			sharp = true
			i++
			continue
		}
		if phase == 0 && (c == '+' || c == '-' || c == '0' || c == ' ') {
			i++
			continue
		}
		if '0' <= c && c <= '9' {
			if phase == 0 {
				phase = 1
				n = 1
				i++
				continue
			}
			if n >= 7 {
				return 0, false, 0, false
			}
			n++
			i++
			continue
		}
		if phase < 2 && c == '.' && i+1 < len(format) {
			phase = 2
			n = 0
			i++
			continue
		}
		if c == '*' || c == '[' {
			return 0, false, 0, false
		}
		return int(c), sharp && (c == 'v' || c == 'w'), i + 1, true
	}
	return -1, false, i, true
}

// visitKind: printValue of x by its kind, without its methods: the model follows it for the
// integer and string kinds, which read no memory, and is not defined for the others.
func visitKind(x any) {
	if isStrKind(x) {
		return
	}
	if isIntKind(x) {
		return
	}
	notModelled()
}

// visitArg calls the methods of x that Go's printArg calls under the directive (verb, sharpV),
// and nothing else; the output is not modelled.
// callError calls e.Error() as printArg's handleMethods does. Go calls it under catchPanic, which
// recovers a panic of the method and prints it ("%!v(PANIC=Error method: ...)"), then goes on; the
// model does not follow that: it is stuck there (notModelled), never panicking where Go recovers.
func callError(e error) {
	defer func() {
		if recover() != nil {
			notModelled()
		}
	}()
	e.Error()
}

// callString calls s.String(), as callError calls Error().
func callString(s interface{ String() string }) {
	defer func() {
		if recover() != nil {
			notModelled()
		}
	}()
	s.String()
}

func visitArg(x any, verb byte, sharpV bool, wrapErrs bool) {
	if x == nil {
		return
	}
	if verb == 'T' || verb == 'p' {
		return
	}
	if isBasic(x) {
		return
	}
	if b, ok := x.([]byte); ok {
		_ = string(b) // printArg's fmtBytes: reads b, calls no method, under every verb
		return
	}
	if ss, ok := x.([]string); ok {
		readStrings(ss) // printValue: reads the elements, calls no method, under every verb
		return
	}
	if verb == 'w' {
		if _, ok := x.(error); !ok || !wrapErrs {
			visitKind(x)
			return
		}
		verb = 'v'
	}
	if _, ok := x.(interface{ Format(State, rune) }); ok {
		notModelled()
	}
	if sharpV {
		if _, ok := x.(interface{ GoString() string }); ok {
			notModelled()
		}
	} else if verb == 'v' || verb == 's' || verb == 'x' || verb == 'X' || verb == 'q' {
		if e, ok := x.(error); ok {
			callError(e)
			return
		}
		if s, ok := x.(interface{ String() string }); ok {
			if _, ok := x.(interface{ CanInterface() bool }); ok {
				notModelled() // a reflect.Value, which printArg unwraps
			}
			callString(s)
			return
		}
	}
	visitKind(x)
}

// printOperand prints x as Go's p.printArg(x, 'v') does on a printer without flags, width or
// precision, as newPrinter leaves it and as doPrintf does before a bare %v (clearflags): it formats
// x as doPrintf formats an inert argument of %v (formatArg: the integers and strings, named types
// without methods included), with one append, as Go does. For any other x it calls what printArg
// calls of x (visitArg) and appends arbitrary strings, in any pieces. A []byte or []string, which
// doPrintf formats (writeSlice), is among those: Fprintln's spec does not say what they hold.
func printOperand(b *buffer, x any) {
	if inert(x) {
		s, _, ok := formatArg("%v", 0, x)
		if ok {
			b.writeString(s)
			return
		}
	}
	writeArbitrary(b)
	visitArg(x, 'v', false, false)
	writeArbitrary(b)
}

// visitRest goes through the directives of format from index i, the arguments from argNum,
// calling what Go calls of each argument (visitArg), and then of each argument left over (Go's
// %!(EXTRA ...), under %v). Before each argument it appends arbitrary strings to b
// (writeArbitrary): what Go's printer has appended to its buffer by then, which a method of the
// argument can read through a slice of the buffer that a writer kept (Fprintf hands the buffer to
// w.Write, and the pool hands the printer out again). It returns the indices of the arguments of
// the %w directives, and whether it gave up at a directive the model does not follow, every
// argument being inert.
func visitRest(b *buffer, format string, i int, a []any, argNum int, wrapErrs bool) ([]int, bool) {
	var wrapped []int
	for i < len(format) {
		if format[i] != '%' {
			i++
			continue
		}
		verb, sharpV, next, ok := parseDirective(format, i+1)
		if !ok {
			if allInert(a) {
				return wrapped, true
			}
			notModelled()
		}
		i = next
		if verb < 0 || verb == '%' {
			continue
		}
		if argNum >= len(a) {
			continue
		}
		if verb == 'w' {
			wrapped = append(wrapped, argNum)
		}
		writeArbitrary(b)
		visitArg(a[argNum], byte(verb), sharpV, wrapErrs)
		argNum++
	}
	for argNum < len(a) {
		writeArbitrary(b)
		visitArg(a[argNum], 'v', false, wrapErrs)
		argNum++
	}
	return wrapped, false
}

// writeArbitrary appends one or more arbitrary strings to b (chooseString), each with one
// writeString: Go's printer appends to its buffer piece by piece, and as GooseLang's append chooses
// a new capacity freely when it reallocates, these appends can leave b as Go's leaves its buffer,
// in content, backing array and capacity.
func writeArbitrary(b *buffer) {
	b.writeString(chooseString())
	for arbitraryBool() {
		b.writeString(chooseString())
	}
}

// doPrintf appends the formatted string to b and returns the indices of the arguments of the %w
// directives, and whether those are unknown (visitRest gave up). It formats, up to the first
// directive it does not format or whose argument is not inert, in the pieces Go's printer appends:
// each run of the format without a '%' with one append, a "%%" with one, a string or an integer
// (formatArg: fmtS and fmtInteger, whose padding is in the same append) with one, and a []byte or
// []string as writeSlice says. The pieces matter: an append that does not fit leaves the earlier
// ones in the old array, which a writer that kept the slice of an earlier call reads
// (TestModelAlias). From that directive on, visitRest makes the calls Go makes, with arbitrary
// strings appended before each, and arbitrary strings end the output (writeArbitrary: any pieces).
func doPrintf(b *buffer, format string, a []any, wrapErrs bool) ([]int, bool) {
	var argNum int
	var i int
	for i < len(format) {
		if format[i] != '%' {
			lasti := i
			for i < len(format) && format[i] != '%' {
				i++
			}
			b.writeString(format[lasti:i])
			continue
		}
		if i+1 < len(format) && format[i+1] == '%' {
			b.writeByte('%')
			i += 2
			continue
		}
		if argNum < len(a) {
			next, ok := writeSlice(b, format, i, a[argNum])
			if ok {
				argNum++
				i = next
				continue
			}
		}
		if argNum < len(a) && inert(a[argNum]) {
			s, next, ok := formatArg(format, i, a[argNum])
			if ok {
				b.writeString(s)
				argNum++
				i = next
				continue
			}
		}
		wrapped, unknown := visitRest(b, format, i, a, argNum, wrapErrs)
		writeArbitrary(b)
		return wrapped, unknown
	}
	if argNum < len(a) {
		wrapped, unknown := visitRest(b, format, i, a, argNum, wrapErrs)
		writeArbitrary(b)
		return wrapped, unknown
	}
	return nil, false
}

// errorfResult: the error errorf returns of the message s, the indices wrapped of the arguments
// of its %w directives, and whether those are unknown (doPrintf's results): errors.New(s) when no
// %w directive had an argument, a *wrapError holding the argument as an error (nil if it is not
// one) when one had, a *wrapErrors holding those of the arguments that are errors when several
// had (Go sorts and deduplicates them only after an argument index, which the model does not
// follow: parseDirective refuses '['). Where doPrintf gave up on a directive it does not follow,
// every argument being inert (none is an error), the error is any of the three, holding no error.
func errorfResult(s string, wrapped []int, unknown bool, a []any) error {
	if unknown {
		n := arbitrary()
		if n == 0 {
			return errors.New(s)
		}
		if n == 1 {
			return &wrapError{msg: s}
		}
		return &wrapErrors{msg: s}
	}
	if len(wrapped) == 0 {
		return errors.New(s)
	}
	if len(wrapped) == 1 {
		w := &wrapError{msg: s}
		w.err, _ = a[wrapped[0]].(error)
		return w
	}
	var errs []error
	for _, argNum := range wrapped {
		if e, ok := a[argNum].(error); ok {
			errs = append(errs, e)
		}
	}
	return &wrapErrors{s, errs}
}
