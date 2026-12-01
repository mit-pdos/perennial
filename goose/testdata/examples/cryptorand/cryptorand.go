// Package cryptorand is an example of a program over crypto/rand's default
// reader: 16 random bytes, read with io.ReadFull of rand.Reader (as
// github.com/google/uuid's NewRandomFromReader does) and with rand.Read.
package cryptorand

import (
	"crypto/rand"
	"io"
)

// Fill reads 16 bytes from rand.Reader with io.ReadFull. It panics on an
// error.
func Fill() []byte {
	b := make([]byte, 16)
	if _, err := io.ReadFull(rand.Reader, b); err != nil {
		panic(err)
	}
	return b
}

// Read reads 16 bytes with rand.Read. It panics on an error or a short read.
func Read() []byte {
	b := make([]byte, 16)
	n, err := rand.Read(b)
	if err != nil || n != len(b) {
		panic("short read")
	}
	return b
}
