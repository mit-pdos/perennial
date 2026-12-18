# minigo

A compiler, written in Lean, from a tiny subset of Go to RISC-V Linux binaries.
It is an experiment towards a compiler correctness proof: for now there is only
the compiler, as plain total functions.

| File | |
|---|---|
| `MiniGo/Syntax.lean` | the abstract syntax of programs |
| `MiniGo/Compiler.lean` | code generation, and `compile : Program → Option (List Byte)`, which returns the bytes of an executable |
| `MiniGo/Asm.lean` | the RV64IM instructions used, and their encoding |
| `MiniGo/Elf.lean` | the ELF file around the code |
| `MiniGo/Main.lean` | writes the executable to a file |
| `cmd/minigo-ast` | the front end, in Go: translates Go source to a `Program` |

The front end is unverified and meant to stay trusted. It parses and type-checks
with Go's standard library (`go/parser`, `go/types`).

## Language

A program is a `package main` whose only declaration is `func main()`. The
statements of `main` are

    var x uint64
    var x uint64 = e        (also var x = e and x := e, if e is a uint64)
    x = e
    _ = e

where `e` is a `uint64` expression made of variables, constants, parentheses, and
`+`, `-`, `*`, `/`, `%`. Go's type checker evaluates constant expressions, so
`1<<63 - 1` becomes a single literal. The front end rejects everything else.

Arithmetic wraps around modulo 2^64. Dividing by zero panics: the binary exits
with status 2, like a Go program, but prints no message. Otherwise it exits with
status 0. Exiting is its only system call.

`compile` fails if a variable is undeclared or declared twice, or if the program
needs more than 256 stack slots, for its variables and the temporaries of its
deepest expression together. The generated code is described at the top of
`Compiler.lean`.

## Usage

From the root of the repository, with Go 1.26 and Lean's `lake` on the `PATH`:

    lake build MiniGo
    go run ./minigo/cmd/minigo-ast < minigo/testdata/example.go > example.lean
    lake env lean --run example.lean example
    qemu-riscv64 ./example; echo $?

The example exits with status 2.

## Tests

    go test ./minigo/...

`TestDifferential` compiles fixed and random programs with both minigo and the Go
toolchain, and compares exit statuses and (through a hash) the final values of
the variables. It runs the binaries with `qemu-riscv64`, or `$QEMU_RISCV64` if
set, and is skipped if there is none. The other tests cover what the front end
accepts and rejects.
