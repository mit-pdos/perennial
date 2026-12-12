package minigo

const (
	tokEOF     byte = iota
	tokNewline      // a newline that ends a statement
	tokWord         // an identifier or keyword
	tokInt          // a decimal literal, with its value in val
	tokPunct        // a single character
)

type token struct {
	kind byte
	text string
	val  uint64
	line uint64
}

func isLetter(c byte) bool {
	return ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'
}

func isDigit(c byte) bool {
	return '0' <= c && c <= '9'
}

func isPunct(c byte) bool {
	return c == '+' || c == '-' || c == '*' || c == '/' || c == '%' ||
		c == '=' || c == '(' || c == ')' || c == '{' || c == '}'
}

// endsStmt says whether a newline after t ends the statement (Go's automatic
// semicolon insertion).
func endsStmt(t token) bool {
	return t.kind == tokWord || t.kind == tokInt || t.text == ")" || t.text == "}"
}

// lex splits src into tokens. The last token is always the only tokEOF.
func lex(src []byte) ([]token, *Error) {
	var toks []token
	var last token
	var line uint64 = 1
	var i uint64 = 0
	n := uint64(len(src))
	for i < n {
		c := src[i]
		start := i
		if c == ' ' || c == '\t' {
			i++
			continue
		}
		if c == '\n' {
			if endsStmt(last) {
				last = token{kind: tokNewline, line: line}
				toks = append(toks, last)
			}
			line++
			i++
			continue
		}
		if c == '/' && i+1 < n && src[i+1] == '/' {
			i += 2
			// The space rules out compiler directives, such as //go:embed.
			if i < n && src[i] != ' ' && src[i] != '\n' {
				return nil, &Error{line, "a comment must start with \"// \""}
			}
			for i < n && src[i] != '\n' {
				if src[i] >= 128 || (src[i] < ' ' && src[i] != '\t') {
					return nil, &Error{line, "unsupported character in comment"}
				}
				i++
			}
			continue
		}
		if isLetter(c) {
			for i < n && (isLetter(src[i]) || isDigit(src[i])) {
				i++
			}
			last = token{kind: tokWord, text: string(src[start:i]), line: line}
		} else if isDigit(c) {
			var v uint64 = 0
			for i < n && isDigit(src[i]) {
				d := uint64(src[i] - '0')
				if v > (1<<64-1-d)/10 {
					return nil, &Error{line, "literal does not fit in uint64"}
				}
				v = v*10 + d
				i++
			}
			if c == '0' && i-start > 1 {
				return nil, &Error{line, "octal literals are not supported"}
			}
			last = token{kind: tokInt, text: string(src[start:i]), val: v, line: line}
		} else if isPunct(c) {
			i++
			last = token{kind: tokPunct, text: string(src[start:i]), line: line}
		} else {
			return nil, &Error{line, "unsupported character"}
		}
		toks = append(toks, last)
	}
	if endsStmt(last) {
		toks = append(toks, token{kind: tokNewline, line: line})
	}
	return append(toks, token{kind: tokEOF, line: line}), nil
}
