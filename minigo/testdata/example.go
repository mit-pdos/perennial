package main

func main() {
	var x uint64 = 6
	var y uint64
	y = x*7 + 100/x
	x = y % 10
	// Division by zero panics, so this exits with status 2 exactly if x is 8.
	_ = 1 / (x - 8)
}
