# minigo

A compiler, written in Go, from a tiny subset of Go to RISC-V (RV64IM) Linux
executables. It exists to experiment with proving a Go compiler correct, so both
the language and the compiler are as small as possible.

    go run ./minigo/cmd/minigo < minigo/testdata/example.go > example
    chmod +x example && qemu-riscv64 ./example; echo $?    # 2

## Language

A program is one `main` function that declares `uint64` variables and does
arithmetic on them:

    program = "package" "main" NL "func" "main" "(" ")" "{" { stmt NL } "}" NL
    stmt    = "var" ident "uint64" [ "=" expr ]
            | ident "=" expr
            | "_" "=" expr
    expr    = term { ("+" | "-") term }
    term    = factor { ("*" | "/" | "%") factor }
    factor  = decimal | ident | "(" expr ")"

`NL` is a newline where Go would insert a semicolon; other newlines are ignored.
Comments are `// ` to the end of the line.

Arithmetic wraps modulo 2^64. A program exits with status 0, or with status 2
when it divides by zero, as in Go. Unlike Go, it then prints no panic message.
Nothing else about a run is observable: there is no output.

minigo is meant to accept only programs that Go accepts, with the same meaning.
That is why it rejects some things that fit the grammar:

* as Go does: undefined, redeclared and unused variables, literals that do not
  fit, division by the constant 0;
* operators on two literals, like `1 - 2`, which Go evaluates at compile time
  with arbitrary precision, and `_ = 1`, where the constant is an `int`;
* a variable called `uint64`, which would hide the type;
* octal literals, non-ASCII characters, and comments without the space, which
  can be compiler directives (`//go:embed`).

A program also has at most 256 stack slots, for variables and the temporaries of
the deepest expression together; beyond that it is rejected.

## Compiler

`Compile` is a function from source bytes to an ELF file or an error:

| File         | Step                                                        |
|--------------|-------------------------------------------------------------|
| `lex.go`     | bytes to tokens, with Go's newline rule                     |
| `parse.go`   | tokens to `[]Stmt`, resolving names and checking the program |
| `codegen.go` | `[]Stmt` to RV64IM instruction words                        |
| `elf.go`     | instruction words to an executable                          |

After parsing (`ast.go`) there is a single kind of statement, "evaluate an
expression and store it in variable number i, or discard it": declarations and
assignments differ only in whether i is new.

The generated code has a 2048-byte frame at `sp`. Variable i lives in slot i, at
`sp + 8*i`; a statement's temporaries use the slots after the variables declared
so far. An expression leaves its value in `t0`. The only branch is the one at
each division that skips the exit with status 2.

## Tests

    QEMU_RISCV64=/path/to/qemu-riscv64 go test ./minigo

`TestDifferential` compares random programs compiled by minigo with the same
programs compiled by the Go toolchain: exit statuses, and a hash of the final
values of the variables. It is skipped if there is no `qemu-riscv64`.
`TestSubset` checks that `go/types` accepts every mutated program that minigo
accepts.
