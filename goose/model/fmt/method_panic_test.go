package fmt_test

// The evidence that the model printer's callError and callString (visitArg) may be stuck where an
// argument's method panics: gc's printer recovers the panic.

import (
	"bytes"
	"fmt"
	"strings"
	"testing"
)

type panickingError struct{}

func (panickingError) Error() string { panic("boom") }

type panickingStringer struct{}

func (panickingStringer) String() string { panic("boom") }

// TestMethodPanicRecovered is the evidence for callError and callString (visitArg): gc's printer
// recovers a panic of an argument's Error() or String() (catchPanic), prints it, and returns
// normally, so a program that would catch the panic itself goes on differently. The model is
// stuck there (notModelled) rather than letting the panic reach the caller.
func TestMethodPanicRecovered(t *testing.T) {
	var buf bytes.Buffer
	n, err := fmt.Fprintf(&buf, "%v %s", panickingError{}, panickingStringer{})
	if err != nil || n != buf.Len() || !strings.Contains(buf.String(), "PANIC=") {
		t.Fatalf("Fprintf = %d, %v, %q: gc no longer recovers the method's panic", n, err, buf.String())
	}
	for _, arg := range []any{panickingError{}, panickingStringer{}} {
		if !runModel(func() { modelFprintf(&buf, "%v", arg) }) {
			t.Fatalf("the model does not get stuck on a panicking method of %T", arg)
		}
		if !runModel(func() { modelSprintf("%s", arg) }) {
			t.Fatalf("the model's Sprintf does not get stuck on a panicking method of %T", arg)
		}
	}
}

// nestedStringer's String and nestedError's Error panic with a value whose own method panics again.
type nestedStringer struct{}

func (nestedStringer) String() string { panic(nestedStringer{}) }

type nestedError struct{}

func (nestedError) Error() string { panic(nestedError{}) }

// TestMethodPanicNested: when the value of a method's panic panics again as it is printed, gc's
// catchPanic panics with it, so the panic leaves the call (and, not recovered, ends the program:
// "fatal error: panic while printing panic value"). The model neither returns nor panics there: it
// is stuck, as for every panic of a method.
func TestMethodPanicNested(t *testing.T) {
	for _, arg := range []any{nestedStringer{}, nestedError{}} {
		var buf bytes.Buffer
		for name, f := range map[string]func(){
			"Fprintf":  func() { fmt.Fprintf(&buf, "%v", arg) },
			"Fprint":   func() { fmt.Fprint(&buf, arg) },
			"Fprintln": func() { fmt.Fprintln(&buf, arg) },
			"Sprintf":  func() { _ = fmt.Sprintf("%v", arg) },
			"Errorf":   func() { _ = fmt.Errorf("%v", arg) },
		} {
			got := func() (r any) {
				defer func() { r = recover() }()
				f()
				return nil
			}()
			if got != arg {
				t.Errorf("%s of %T: recovered %T, want the method's own panic value", name, arg, got)
			}
		}
		for name, f := range map[string]func(){
			"Fprintf":  func() { modelFprintf(&buf, "%v", arg) },
			"Sprintf":  func() { modelSprintf("%v", arg) },
			"visitArg": func() { visitArg(arg, 'v', false, false) },
		} {
			if !runModel(f) {
				t.Errorf("the model's %s of %T is not stuck", name, arg)
			}
		}
	}
}
