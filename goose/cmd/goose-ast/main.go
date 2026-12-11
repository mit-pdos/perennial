// goose-ast exports type-checked Go packages as Lean terms of type
// Perennial.Goose.Go.Package (Perennial/Goose/GoAst.lean), the input of Lean
// goose. It loads packages as goose does (build tags, overlays, model
// overlays), and writes the export of package <path> to
// <out>/<path as goose names it>.lean.
package main

import (
	"flag"
	"fmt"
	"os"
	"path"

	"github.com/mit-pdos/perennial/goose/glang"
	"github.com/mit-pdos/perennial/goose/goast"
	"github.com/mit-pdos/perennial/goose/util"
)

func main() {
	flag.Usage = func() {
		fmt.Fprintln(flag.CommandLine.Output(), "Usage: goose-ast [options] <path to go package> ...")
		flag.PrintDefaults()
	}
	var outRootDir, modDir, configDir string
	flag.StringVar(&outRootDir, "out", "Perennial/GoSource", "root directory for output")
	flag.StringVar(&modDir, "dir", ".", "directory containing necessary go.mod")
	flag.StringVar(&configDir, "configdir", "Perennial/Code", "directory of the goose configs (for model overlays)")
	var load util.LoadFlags
	load.Register(flag.CommandLine, "as for goose")
	flag.Parse()

	pkgs, _, err := util.LoadPackages(modDir, configDir, false, load.Options(), flag.Args()...)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	for _, pkg := range pkgs {
		if len(pkg.Errors) > 0 {
			for _, e := range pkg.Errors {
				fmt.Fprintln(os.Stderr, e)
			}
			os.Exit(1)
		}
		outFile := path.Join(outRootDir, glang.ImportToLeanPath(pkg.PkgPath))
		if err := os.MkdirAll(path.Dir(outFile), 0777); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		if err := util.WriteFileIfChanged(outFile, []byte(goast.Export(pkg)), 0666); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
	}
}
