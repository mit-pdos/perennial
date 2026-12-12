// Command minigo compiles a minigo program on standard input to a RISC-V Linux
// executable on standard output.
package main

import (
	"io"
	"os"
	"strconv"

	"github.com/mit-pdos/perennial/minigo"
)

func main() {
	src, err := io.ReadAll(os.Stdin)
	if err != nil {
		os.Stderr.WriteString(err.Error() + "\n")
		os.Exit(1)
	}
	bin, cerr := minigo.Compile(src)
	if cerr != nil {
		os.Stderr.WriteString("line " + strconv.FormatUint(cerr.Line, 10) + ": " + cerr.Msg + "\n")
		os.Exit(1)
	}
	if _, err := os.Stdout.Write(bin); err != nil {
		os.Stderr.WriteString(err.Error() + "\n")
		os.Exit(1)
	}
}
