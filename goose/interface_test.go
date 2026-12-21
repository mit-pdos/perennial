package goose

import (
	"go/token"
	"go/types"
	"strings"
	"testing"

	"github.com/mit-pdos/perennial/goose/declfilter"
	"github.com/mit-pdos/perennial/goose/glang"
	"github.com/stretchr/testify/assert"
	"golang.org/x/tools/go/packages"
)

func TestLeanChunks(t *testing.T) {
	assert := assert.New(t)
	decl := func(s string) glang.Decl { return glang.VerbatimDecl{Content: s} }
	class := func(s string, fields int) glang.Decl {
		return typeAssumptionsDecl{VerbatimDecl: glang.VerbatimDecl{Content: s}, fields: fields}
	}
	pkgClass := packageAssumptionsDecl{glang.VerbatimDecl{Content: "Assumptions"}}

	// a small package stays in one module
	f := glang.File{PkgPath: "example.com/p", Decls: []glang.Decl{decl("a"), class("A", 10), pkgClass}}
	leanChunks(&f)
	assert.Nil(f.Chunks)
	assert.Len(f.Decls, 3)

	f = glang.File{
		PkgPath: "example.com/p",
		Header:  "public import Perennial.Golang.Defn\n",
		Footer:  "footer",
		Decls: []glang.Decl{decl("a"), class("A", 700), decl("b"), class("B", 300),
			class("C", 10), decl("c"), pkgClass},
	}
	leanChunks(&f)
	assert.Equal([]glang.Decl{decl("a"), decl("b"), decl("c")}, f.Chunks["chunk0"].Decls)
	assert.Equal("public import Perennial.Golang.Defn\n", f.Chunks["chunk0"].Header)
	assert.Equal([]glang.Decl{class("A", 700)}, f.Chunks["chunk1"].Decls)
	assert.Equal([]glang.Decl{class("B", 300), class("C", 10)}, f.Chunks["chunk2"].Decls)
	assert.Len(f.Chunks, 3)
	assert.True(strings.HasPrefix(f.Chunks["chunk2"].Header,
		"public import Perennial.Code.example_com.p.chunk0\n\n"))
	assert.Equal("footer", f.Chunks["chunk2"].Footer)
	assert.Equal([]glang.Decl{pkgClass}, f.Decls)
	assert.True(strings.HasPrefix(f.Header,
		"public import Perennial.Code.example_com.p.chunk0\n"+
			"public import Perennial.Code.example_com.p.chunk1\n"+
			"public import Perennial.Code.example_com.p.chunk2\n\n"))
}

func TestLeanChunksImpls(t *testing.T) {
	assert := assert.New(t)
	decl := func(s string) glang.Decl { return glang.VerbatimDecl{Content: s} }
	impl := func(name string, size int) funcImplDecl {
		return funcImplDecl{glang.FuncDecl{Name: name, Body: glang.VerbatimExpr(strings.Repeat("x", size))}}
	}
	class := func(s string, fields int) glang.Decl {
		return typeAssumptionsDecl{VerbatimDecl: glang.VerbatimDecl{Content: s}, fields: fields}
	}
	pkgClass := packageAssumptionsDecl{glang.VerbatimDecl{Content: "Assumptions"}}
	f0, f1, f2 := impl("A.f.impl", 300*1024), impl("B.g.impl", 300*1024), impl("h.impl", 300*1024)

	// small bodies stay in the package's module
	f := glang.File{PkgPath: "example.com/p", Decls: []glang.Decl{decl("a"), impl("f.impl", 10), class("A", 10), pkgClass}}
	leanChunks(&f)
	assert.Nil(f.Chunks)

	// the bodies are split, the classes are not: the classes stay with the
	// Assumptions class in the package's module, which imports every chunk
	f = glang.File{
		PkgPath: "example.com/p",
		Header:  "public import Perennial.Golang.Defn\n",
		Decls:   []glang.Decl{decl("a"), f0, f1, class("A", 10), f2, decl("b"), pkgClass},
	}
	leanChunks(&f)
	assert.Equal([]glang.Decl{decl("a"), decl("b")}, f.Chunks["chunk0"].Decls)
	assert.Equal([]glang.Decl{f0, f1}, f.Chunks["chunk1"].Decls)
	assert.Equal([]glang.Decl{f2}, f.Chunks["chunk2"].Decls)
	assert.Len(f.Chunks, 3)
	assert.True(strings.HasPrefix(f.Chunks["chunk2"].Header,
		"public import Perennial.Code.example_com.p.chunk0\n\n"))
	assert.Equal([]glang.Decl{class("A", 10), pkgClass}, f.Decls)
	assert.True(strings.HasPrefix(f.Header,
		"public import Perennial.Code.example_com.p.chunk0\n"+
			"public import Perennial.Code.example_com.p.chunk1\n"+
			"public import Perennial.Code.example_com.p.chunk2\n\n"))

	// both split: the class chunks come first, each importing the chunks of
	// the bodies it names
	cA := class("x : MethodUnfold (go.GoType.PointerType A.ty) go!\"f\" A.f.impl", 700)
	cB := class("y : FuncUnfold h [] (h.impl)", 400)
	f = glang.File{
		PkgPath: "example.com/p",
		Decls:   []glang.Decl{decl("a"), f0, f1, f2, cA, cB, pkgClass},
	}
	leanChunks(&f)
	assert.Equal([]glang.Decl{decl("a")}, f.Chunks["chunk0"].Decls)
	assert.Equal([]glang.Decl{cA}, f.Chunks["chunk1"].Decls)
	assert.Equal([]glang.Decl{cB}, f.Chunks["chunk2"].Decls)
	assert.Equal([]glang.Decl{f0, f1}, f.Chunks["chunk3"].Decls)
	assert.Equal([]glang.Decl{f2}, f.Chunks["chunk4"].Decls)
	assert.True(strings.HasPrefix(f.Chunks["chunk1"].Header,
		"public import Perennial.Code.example_com.p.chunk0\n"+
			"public import Perennial.Code.example_com.p.chunk3\n\n"))
	assert.True(strings.HasPrefix(f.Chunks["chunk2"].Header,
		"public import Perennial.Code.example_com.p.chunk0\n"+
			"public import Perennial.Code.example_com.p.chunk4\n\n"))
	assert.Equal([]glang.Decl{pkgClass}, f.Decls)
}

func TestInitializePkgIdent(t *testing.T) {
	assert := assert.New(t)
	cases := []struct {
		pkgPath string
		wantId  string
	}{
		{"container/list", "pkg_id.container.list"},
		{"example.com/Set", "pkg_id.example_com.Set"},
		{"example.com/val", "pkg_id.example_com.val"},
		{"example.com/loc", "pkg_id.example_com.loc"},
		{"example.com/match", "pkg_id.example_com.«match»"},
		{"example.com/import", "pkg_id.example_com.«import»"},
	}
	for _, tc := range cases {
		pkg := &packages.Package{
			PkgPath:   tc.pkgPath,
			Fset:      token.NewFileSet(),
			TypesInfo: &types.Info{},
		}
		ctx := NewPkgCtx(pkg, declfilter.New(declfilter.FilterConfig{}))
		ctx.finalExtraDecls()
		var rendered []string
		for _, d := range ctx.out.finalDecls {
			rendered = append(rendered, d.LeanDecl())
		}
		out := strings.Join(rendered, "\n")
		assert.Contains(out, "PkgInfo "+tc.wantId+" where")
		assert.Contains(out, "package.init "+tc.wantId+")")
	}
}
