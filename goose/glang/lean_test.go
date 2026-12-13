package glang

import (
	"fmt"
	"go/token"
	"strings"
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
	assert.Equal("KeyLiteralValue'", LeanIdent("KeyLiteralValue"))
}

// The Lean names of type parameters: the i-th parameter p of a list has a
// go.GoType binder LeanIdent(n) and a Type binder LeanIdent(TypeParamValue(n)),
// n = TypeParamName(p, i). The binders of any one parameter, and of any two
// different parameters, are distinct; and every binder is a quoted name with
// "#tp", which no name goose writes otherwise has.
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
	names = append(names, "T", "U", "K", "V", "A", "a", "x", "Ä", "_x", "T1", "_0", "_1", "_10")
	// blank parameters, at many positions of a list
	for range 12 {
		names = append(names, "_")
	}
	binder := map[string]string{}
	for k, p := range names {
		n := TypeParamName(p, k)
		for _, b := range []string{LeanIdent(n), LeanIdent(TypeParamValue(n))} {
			if q, ok := binder[b]; ok && q != p {
				t.Errorf("type parameters %q and %q share the Lean binder %s", q, p, b)
			}
			binder[b] = p
			if !strings.HasPrefix(b, "«") || !strings.Contains(b, "#tp") {
				t.Errorf("type parameter %q has the binder %s, not a quoted name with #tp", p, b)
			}
		}
		if LeanIdent(n) == LeanIdent(TypeParamValue(n)) {
			t.Errorf("type parameter %q has both binders named %s", p, LeanIdent(n))
		}
	}
}

func TestBlankTypeParamNames(t *testing.T) {
	assert := assert.New(t)
	assert.Equal("_#tp0", TypeParamName("_", 0))
	assert.Equal("_#tp3", TypeParamName("_", 3))
	assert.Equal("T#tp", TypeParamName("T", 3))
	assert.Equal("Index#tp", TypeParamName("Index", 0))
	assert.Equal("_0#tp", TypeParamName("_0", 0))
	assert.Equal("«T#tp»", LeanIdent(TypeParamName("T", 0)))
	assert.Equal("«T#tp'»", LeanIdent(TypeParamValue(TypeParamName("T", 0))))
	assert.Equal("«Loc#tp»", LeanIdent(TypeParamName("Loc", 0)))
	assert.Equal("«end#tp'»", LeanIdent(TypeParamValue(TypeParamName("end", 0))))
	assert.Equal("«_#tp0»", LeanIdent(TypeParamName("_", 0)))
	assert.Equal("«_#tp1'»", LeanIdent(TypeParamValue(TypeParamName("_", 1))))

	// a blank parameter's name is no Go identifier's, and differs at each
	// position
	seen := map[string]int{}
	for i := range 100 {
		n := TypeParamName("_", i)
		assert.False(token.IsIdentifier(n), n)
		if j, ok := seen[n]; ok {
			t.Errorf("blank type parameters %d and %d are both named %s", j, i, n)
		}
		seen[n] = i
	}

	// nor is any binder of a type parameter the name of a blank struct
	// field ("_#<i>", goose's fieldName) or of its projection ("_#<i>'"),
	// which proofgen binds beside the type parameters
	var params []string
	for i := range 100 {
		params = append(params, TypeParamName("_", i))
	}
	params = append(params, "T", "Index", "Val", "_0")
	for _, p := range params {
		for _, b := range []string{LeanIdent(p), LeanIdent(TypeParamValue(p))} {
			for i := range 100 {
				f := "_#" + fmt.Sprint(i)
				for _, fb := range []string{LeanIdent(f), LeanQuoteComponent(f + "'")} {
					if b == fb {
						t.Errorf("type parameter %q's binder %s is blank field %d's name", p, b, i)
					}
				}
			}
		}
	}
}
