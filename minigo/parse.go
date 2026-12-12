package minigo

// maxSlots is the number of 8-byte stack slots a program has for variables
// and temporaries together.
const maxSlots uint64 = 256

type variable struct {
	name string
	used bool
	line uint64
}

// parser reads toks from pos on. The first error is kept in err, and moves pos
// to the final tokEOF, which nothing consumes, so that parsing winds down
// without every caller checking for errors.
type parser struct {
	toks []token
	pos  uint64
	vars []variable
	err  *Error
}

func (p *parser) fail(line uint64, msg string) {
	if p.err == nil {
		p.err = &Error{line, msg}
	}
	p.pos = uint64(len(p.toks)) - 1
}

func (p *parser) peek() token {
	return p.toks[p.pos]
}

func (p *parser) next() token {
	t := p.toks[p.pos]
	if t.kind != tokEOF {
		p.pos++
	}
	return t
}

// at says whether the next token is the keyword or character text.
func (p *parser) at(text string) bool {
	return p.peek().text == text
}

func (p *parser) expect(text string) {
	t := p.next()
	if t.text != text {
		p.fail(t.line, "expected "+text)
	}
}

func (p *parser) expectNewline() {
	t := p.next()
	if t.kind != tokNewline {
		p.fail(t.line, "expected end of line")
	}
}

// isReserved says whether s is a keyword of Go, or uint64: Go would allow a
// variable of that name, which would then hide the type.
func isReserved(s string) bool {
	return s == "break" || s == "case" || s == "chan" || s == "const" ||
		s == "continue" || s == "default" || s == "defer" || s == "else" ||
		s == "fallthrough" || s == "for" || s == "func" || s == "go" ||
		s == "goto" || s == "if" || s == "import" || s == "interface" ||
		s == "map" || s == "package" || s == "range" || s == "return" ||
		s == "select" || s == "struct" || s == "switch" || s == "type" ||
		s == "var" || s == "uint64"
}

// lookup returns the index of the variable called name.
func (p *parser) lookup(name string) (uint64, bool) {
	for i := uint64(0); i < uint64(len(p.vars)); i++ {
		if p.vars[i].name == name {
			return i, true
		}
	}
	return 0, false
}

func (p *parser) factor() *Expr {
	t := p.next()
	if t.kind == tokInt {
		return &Expr{Op: OpLit, Val: t.val}
	}
	if t.kind == tokWord {
		i, ok := p.lookup(t.text)
		if ok {
			p.vars[i].used = true
			return &Expr{Op: OpVar, Val: i}
		}
		p.fail(t.line, "undefined: "+t.text)
	} else if t.text == "(" {
		e := p.expr()
		p.expect(")")
		return e
	}
	p.fail(t.line, "expected an operand")
	return &Expr{Op: OpLit}
}

// binary builds `l op r`. Go evaluates operators on two constants at compile
// time, with arbitrary precision, and rejects constant zero divisors; this
// language has neither, so that every operator is a runtime uint64 operation.
func (p *parser) binary(op token, l *Expr, r *Expr) *Expr {
	if l.Op == OpLit && r.Op == OpLit {
		p.fail(op.line, "constant expressions are not supported")
	}
	if (op.text == "/" || op.text == "%") && r.Op == OpLit && r.Val == 0 {
		p.fail(op.line, "division by zero")
	}
	return &Expr{Op: op.text[0], L: l, R: r}
}

func (p *parser) term() *Expr {
	e := p.factor()
	for p.at("*") || p.at("/") || p.at("%") {
		op := p.next()
		e = p.binary(op, e, p.factor())
	}
	return e
}

func (p *parser) expr() *Expr {
	e := p.term()
	for p.at("+") || p.at("-") {
		op := p.next()
		e = p.binary(op, e, p.term())
	}
	return e
}

func (p *parser) stmt() Stmt {
	t := p.next()
	if t.text == "var" {
		x := p.next()
		if x.kind != tokWord || isReserved(x.text) || x.text == "_" {
			p.fail(x.line, "expected a variable name")
		}
		_, dup := p.lookup(x.text)
		if dup {
			p.fail(x.line, "redeclared: "+x.text)
		}
		p.expect("uint64")
		e := &Expr{Op: OpLit}
		if p.at("=") {
			p.next()
			e = p.expr()
		}
		// x is in scope only after its own initializer.
		p.vars = append(p.vars, variable{name: x.text, line: x.line})
		return Stmt{Dst: uint64(len(p.vars)) - 1, E: e}
	}
	if t.kind != tokWord {
		p.fail(t.line, "expected a statement")
	}
	dst, ok := p.lookup(t.text)
	if t.text == "_" {
		dst = Discard
	} else if !ok {
		p.fail(t.line, "undefined: "+t.text)
	}
	p.expect("=")
	e := p.expr()
	if dst == Discard && e.Op == OpLit {
		// Go would give the constant type int.
		p.fail(t.line, "cannot discard a constant")
	}
	return Stmt{Dst: dst, E: e}
}

// temps is the number of temporaries that evaluating e needs.
func temps(e *Expr) uint64 {
	if e.Op == OpLit || e.Op == OpVar {
		return 0
	}
	return max(1, temps(e.L), 1+temps(e.R))
}

// parse parses and checks a program.
func parse(toks []token) ([]Stmt, *Error) {
	p := &parser{toks: toks}
	var prog []Stmt
	p.expect("package")
	p.expect("main")
	p.expectNewline()
	p.expect("func")
	p.expect("main")
	p.expect("(")
	p.expect(")")
	p.expect("{")
	for p.err == nil && !p.at("}") {
		line := p.peek().line
		s := p.stmt()
		p.expectNewline()
		if uint64(len(p.vars))+temps(s.E) > maxSlots {
			p.fail(line, "too many variables or too deep an expression")
		}
		prog = append(prog, s)
	}
	p.expect("}")
	p.expectNewline()
	if p.peek().kind != tokEOF {
		p.fail(p.peek().line, "expected end of file")
	}
	for i := uint64(0); i < uint64(len(p.vars)); i++ {
		if !p.vars[i].used {
			p.fail(p.vars[i].line, "declared and not used: "+p.vars[i].name)
		}
	}
	return prog, p.err
}
