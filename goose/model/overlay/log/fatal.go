// The Go models of log.Fatal, log.Fatalf and log.Fatalln (Perennial/Code/log.toml,
// [model]), spliced into log.go in place of the real declarations.

package log

import "internal/gomodel"

// MODEL: Fatal ends the process with status 1 and does not return. Go's is
//
//	std.output(0, 2, func(b []byte) []byte {
//		return fmt.Append(b, v...)
//	})
//	os.Exit(1)
//
// The model leaves out the output, as the model of Print does
// (Perennial/TrustedCode/log.lean): std is trusted with no allocation, so a
// translated std.output would be stuck on its first load of std. It reads no
// operand and runs no method of one, where Go's fmt.Append reads the operands
// and calls their Error, String, Format or GoString methods, which may block,
// have an effect or panic: the departure of Print's model, accepted as a known
// limitation (docs/KNOWN_LIMITATIONS.md, "log"). A write Go's output blocks on
// (a full stderr pipe) keeps the other goroutines running in Go as after the
// model's exit. Then os.Exit(1): its model is runtime_beforeExit, which does
// nothing (TrustedCode/os.lean), and syscall.Exit, AngelicExit, which
// gomodel.Exit also is (os is not imported: its initializer is not proved).
func Fatal(v ...any) {
	gomodel.Exit(1)
}

// MODEL: Fatalf is Go's Fatal (above) with fmt.Appendf(b, format, v...) in place
// of fmt.Append(b, v...): the same model.
func Fatalf(format string, v ...any) {
	gomodel.Exit(1)
}

// MODEL: Fatalln is Go's Fatal (above) with fmt.Appendln(b, v...) in place of
// fmt.Append(b, v...): the same model.
func Fatalln(v ...any) {
	gomodel.Exit(1)
}
