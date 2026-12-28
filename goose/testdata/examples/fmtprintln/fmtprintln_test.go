package fmtprintln

import "testing"

// TestPrintln runs Println against the real fmt: it does not panic.
func TestPrintln(t *testing.T) {
	if got := Println(); got != "a 12 b c\n" {
		t.Fatalf("Println() = %q", got)
	}
}
