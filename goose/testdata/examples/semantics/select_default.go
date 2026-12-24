package semantics

func testSelectDefaultFirst() bool {
	c1 := make(chan uint64, 1)
	c2 := make(chan uint64)
	select {
	default:
		return false
	case c1 <- 42:
		return <-c1 == 42
	case <-c2:
		return false
	}
}

func testSelectDefaultMiddle() bool {
	c1 := make(chan uint64)
	c2 := make(chan uint64, 1)
	c2 <- 7
	select {
	case <-c1:
		return false
	default:
		return false
	case v, ok := <-c2:
		return v == 7 && ok
	}
}

// The default case is taken, after the channel and the value of each send case
// are evaluated in source order.
func testSelectDefaultMiddleSends() bool {
	var c1, c2 chan uint64
	trace := uint64(0)
	ch := func(c chan uint64, d uint64) chan uint64 {
		trace = trace*10 + d
		return c
	}
	val := func(d uint64) uint64 {
		trace = trace*10 + d
		return d
	}
	select {
	case ch(c1, 1) <- val(2):
		return false
	default:
		return trace == 1234
	case ch(c2, 3) <- val(4):
		return false
	}
}

// The inner select receives from its own channel, not from one of the outer
// select's.
func testSelectDefaultNested() bool {
	var c0, c1 chan uint64
	c2 := make(chan uint64)
	close(c2)
	select {
	case <-c0:
		return false
	case <-c1:
		return false
	default:
		select {
		default:
			return false
		case <-c2:
			return true
		}
	}
}
