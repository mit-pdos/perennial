package cryptorand

import "testing"

// TestFillRead runs Fill and Read against the real crypto/rand: neither
// panics, and each returns 16 bytes.
func TestFillRead(t *testing.T) {
	if b := Fill(); len(b) != 16 {
		t.Fatalf("Fill returned %d bytes, want 16", len(b))
	}
	if b := Read(); len(b) != 16 {
		t.Fatalf("Read returned %d bytes, want 16", len(b))
	}
}
