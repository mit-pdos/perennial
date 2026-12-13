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

	"github.com/mit-pdos/perennial/goose/declfilter"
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
	var all bool
	flag.StringVar(&outRootDir, "out", "Perennial/GoSource", "root directory for output")
	flag.StringVar(&modDir, "dir", ".", "directory containing necessary go.mod")
	flag.BoolVar(&all, "all", false, "export every function, not only those the package's goose config translates")
	flag.StringVar(&configDir, "configdir", "Perennial/Code", "directory of the goose configs (for model overlays)")
	flag.Var(glang.LeanRootFlag{}, "lean-root", glang.LeanRootUsage)
	var load util.LoadFlags
	load.Register(flag.CommandLine, "as for goose")
	flag.Parse()

	pkgs, models, err := util.LoadPackages(modDir, configDir, false, load.Options(), flag.Args()...)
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
		var filter declfilter.DeclFilter
		var config *declfilter.FilterConfig
		if !all {
			c, err := util.ReadConfig(configDir, pkg.PkgPath)
			if err != nil {
				fmt.Fprintln(os.Stderr, err)
				os.Exit(1)
			}
			config = &c
			filter = util.ExtendFilter(pkg, c, declfilter.New(c))
		}
		if err := util.WriteFileIfChanged(outFile, []byte(goast.Export(pkg, config, filter, models, configDir)), 0666); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
	}
}
