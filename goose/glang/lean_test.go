package glang

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestImportToLeanPath(t *testing.T) {
	assert.Equal(t, "github_com/mit_pdos/go_journal.lean",
		ImportToLeanPath("github.com/mit-pdos/go-journal"))
}

func TestLeanIdent(t *testing.T) {
	assert := assert.New(t)
	assert.Equal("lookup'", LeanIdent("lookup"))
	assert.Equal("Foo.impl", LeanIdent(FuncImpl("Foo")))
	assert.Equal("T.M.impl", LeanIdent(TypeMethod("T", "M")))
	assert.Equal("«_».impl", LeanIdent(FuncImpl("_")))
	assert.Equal("T.underlying", LeanIdent(TypeImpl("T")))
	assert.Equal("go.GoType.Named", LeanIdent("go.Named"))
	assert.Equal("«end»", LeanIdent("end"))
}

// The Lean names of type parameters: each parameter p has a go.GoType binder
// LeanIdent(p) and a Type binder LeanIdent(TypeParamValue(p)). The binders of
// any one parameter, and of any two different parameters, are distinct.
func TestTypeParamNames(t *testing.T) {
	assert := assert.New(t)
	assert.Equal("T'", TypeParamValue("T"))
	assert.Equal("Index''", TypeParamValue("Index"))
	assert.Equal("Val''", TypeParamValue("Val"))
	assert.Equal("Index'", LeanIdent("Index"))
	assert.Equal("Index''", LeanIdent(TypeParamValue("Index")))
	assert.Equal("«end»", LeanIdent("end"))
	assert.Equal("end'", LeanIdent(TypeParamValue("end")))
	assert.Equal("«Ä'»", LeanIdent(TypeParamValue("Ä")))

	var names []string
	for _, m := range []map[string]bool{primedNames, LeanShadowNames, LeanKeywords} {
		for n := range m {
			names = append(names, n)
		}
	}
	names = append(names, "T", "U", "K", "V", "A", "a", "x", "Ä", "_x", "T1")
	binder := map[string]string{}
	for _, p := range names {
		for _, b := range []string{LeanIdent(p), LeanIdent(TypeParamValue(p))} {
			if q, ok := binder[b]; ok && q != p {
				t.Errorf("type parameters %q and %q share the Lean binder %s", q, p, b)
			}
			binder[b] = p
		}
		if LeanIdent(p) == LeanIdent(TypeParamValue(p)) {
			t.Errorf("type parameter %q has both binders named %s", p, LeanIdent(p))
		}
	}
}
