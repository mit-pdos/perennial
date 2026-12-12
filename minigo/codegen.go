package minigo

// The generated code keeps everything in a frame of maxSlots 8-byte slots at
// sp: variable i in slot i, and the temporaries of a statement in the slots
// after those of the variables declared so far. An expression leaves its value
// in t0, and uses t1. There are no jumps except over the division-by-zero exit.

const (
	zero uint32 = 0
	sp   uint32 = 2
	t0   uint32 = 5
	t1   uint32 = 6
	a0   uint32 = 10
	a7   uint32 = 17
)

const (
	exitOK    uint32 = 0
	exitPanic uint32 = 2 // what a Go program exits with when it panics
)

// Instruction encodings. Immediates are the raw 12-bit field.

func addi(rd uint32, rs uint32, imm uint32) uint32 {
	return imm<<20 | rs<<15 | rd<<7 | 0x13
}

func slli(rd uint32, rs uint32, shift uint32) uint32 {
	return shift<<20 | rs<<15 | 1<<12 | rd<<7 | 0x13
}

// ld loads slot i into rd.
func ld(rd uint32, i uint64) uint32 {
	return uint32(i)*8<<20 | sp<<15 | 3<<12 | rd<<7 | 0x03
}

// sd stores rs in slot i.
func sd(rs uint32, i uint64) uint32 {
	off := uint32(i) * 8
	return off>>5<<25 | rs<<20 | sp<<15 | 3<<12 | off&31<<7 | 0x23
}

// bnezOver3 skips the next three instructions if rs is not zero.
func bnezOver3(rs uint32) uint32 {
	return zero<<20 | rs<<15 | 1<<12 | 8<<8 | 0x63
}

const ecall uint32 = 0x73

// arith is t0 = t1 op t0.
func arith(op byte) uint32 {
	var funct7, funct3 uint32
	if op == '+' {
		funct7, funct3 = 0, 0
	} else if op == '-' {
		funct7, funct3 = 0x20, 0
	} else if op == '*' {
		funct7, funct3 = 1, 0
	} else if op == '/' {
		funct7, funct3 = 1, 5
	} else {
		funct7, funct3 = 1, 7
	}
	return funct7<<25 | t0<<20 | t1<<15 | funct3<<12 | t0<<7 | 0x33
}

// genExit appends code that exits with the given status.
func genExit(code []uint32, status uint32) []uint32 {
	return append(code, addi(a0, zero, status), addi(a7, zero, 93), ecall)
}

// genLit appends code that sets t0 to v, 11 bits at a time because addi
// sign-extends its 12-bit immediate.
func genLit(code []uint32, v uint64) []uint32 {
	if v < 2048 {
		return append(code, addi(t0, zero, uint32(v)))
	}
	code = genLit(code, v>>11)
	return append(code, slli(t0, t0, 11), addi(t0, t0, uint32(v&2047)))
}

// genExpr appends code that sets t0 to the value of e, using slots from tmp on
// as temporaries.
func genExpr(code []uint32, e *Expr, tmp uint64) []uint32 {
	if e.Op == OpLit {
		return genLit(code, e.Val)
	}
	if e.Op == OpVar {
		return append(code, ld(t0, e.Val))
	}
	code = genExpr(code, e.L, tmp)
	code = append(code, sd(t0, tmp))
	code = genExpr(code, e.R, tmp+1)
	if e.Op == '/' || e.Op == '%' {
		code = append(code, bnezOver3(t0))
		code = genExit(code, exitPanic)
	}
	return append(code, ld(t1, tmp), arith(e.Op))
}

func genProg(prog []Stmt) []uint32 {
	var vars uint64 = 0                   // variables declared so far
	code := []uint32{addi(sp, sp, 0x800)} // sp -= 2048
	for _, s := range prog {
		code = genExpr(code, s.E, vars)
		if s.Dst != Discard {
			code = append(code, sd(t0, s.Dst))
			if s.Dst == vars {
				vars++
			}
		}
	}
	return genExit(code, exitOK)
}
