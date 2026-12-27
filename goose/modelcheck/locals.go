package modelcheck

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Locals describes the local variables of a package that hold one value from
// their declaration on, and those of them declared as a reslice of another
// variable, `y := x[a:b]`.
type Locals struct {
	info *types.Info
	// parameters, receivers, and variables declared by := or var in a function
	declared map[*types.Var]bool
	// variables assigned after their declaration, or whose address is taken
	changed map[*types.Var]bool
	// the variable x of `y := x[a:b]` or `var y = x[a:b]`, by y
	resliced map[*types.Var]*types.Var
}

// NewLocals reads the declarations of a package. files must be all the files
// that hold the statements later given to Assign with the result.
func NewLocals(info *types.Info, files []*ast.File) *Locals {
	l := &Locals{
		info:     info,
		declared: make(map[*types.Var]bool),
		changed:  make(map[*types.Var]bool),
		resliced: make(map[*types.Var]*types.Var),
	}
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			l.visit(n)
			return true
		})
	}
	return l
}

// visit records what n declares, assigns, or takes the address of. A variable
// declared in any other way is not in declared: a named result, which a return
// statement assigns, a range variable, and the variable of a type switch.
func (l *Locals) visit(n ast.Node) {
	switch n := n.(type) {
	case *ast.FuncDecl:
		l.params(n.Recv)
	case *ast.FuncType:
		l.params(n.Params)
	case *ast.AssignStmt:
		for i, lhs := range n.Lhs {
			id, ok := ast.Unparen(lhs).(*ast.Ident)
			if !ok {
				continue
			}
			if v, ok := l.info.Defs[id].(*types.Var); ok {
				var init ast.Expr
				if len(n.Lhs) == len(n.Rhs) {
					init = n.Rhs[i]
				}
				l.declare(v, init)
			} else {
				l.change(id)
			}
		}
	case *ast.ValueSpec:
		for i, id := range n.Names {
			v, ok := l.info.Defs[id].(*types.Var)
			if !ok || v.Pkg() == nil || v.Parent() == v.Pkg().Scope() {
				continue // a constant, blank, or a package variable
			}
			var init ast.Expr
			if len(n.Names) == len(n.Values) {
				init = n.Values[i]
			}
			l.declare(v, init)
		}
	case *ast.RangeStmt:
		l.change(n.Key)
		l.change(n.Value)
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			l.change(n.X)
		}
	case *ast.SelectorExpr:
		// x.M with a pointer receiver is (&x).M.
		if sel := l.info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal {
			_, ptrRecv := types.Unalias(sel.Obj().(*types.Func).Signature().Recv().Type()).(*types.Pointer)
			if ptrRecv {
				l.change(n.X)
			}
		}
	}
}

func (l *Locals) params(fields *ast.FieldList) {
	if fields == nil {
		return
	}
	for _, field := range fields.List {
		for _, id := range field.Names {
			if v, ok := l.info.Defs[id].(*types.Var); ok {
				l.declared[v] = true
			}
		}
	}
}

func (l *Locals) declare(v *types.Var, init ast.Expr) {
	l.declared[v] = true
	if init == nil {
		return
	}
	if s, ok := ast.Unparen(init).(*ast.SliceExpr); ok && isSlice(l.info.TypeOf(s.X)) {
		if x := l.variable(s.X); x != nil {
			l.resliced[v] = x
		}
	}
}

func (l *Locals) change(e ast.Expr) {
	if v := l.variable(e); v != nil {
		l.changed[v] = true
	}
}

// variable returns the variable that e names, or nil.
func (l *Locals) variable(e ast.Expr) *types.Var {
	if e == nil {
		return nil
	}
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil
	}
	v, _ := l.info.Uses[id].(*types.Var)
	return v
}

// origin returns the slice variable that e, a use of a variable, was resliced
// from, through any number of reslices, or nil if e is not a use of a slice
// variable or one of the variables on the way does not hold one value.
func (l *Locals) origin(e ast.Expr) *types.Var {
	v := l.variable(e)
	if v == nil || !isSlice(v.Type()) {
		return nil
	}
	for {
		if !l.declared[v] || l.changed[v] {
			return nil
		}
		x := l.resliced[v]
		if x == nil {
			return v
		}
		v = x
	}
}

// sameArray reports whether l and r, the bases of two places, are slices of one
// slice x: x itself, or local variables declared as reslices of it, all
// holding one value from their declaration on. Then an element of l and an
// element of r are elements of x's array, at whole multiples of the element's
// size, so the two places are disjoint or the same place, as in sameBase.
func (c checker) sameArray(l, r ast.Expr) bool {
	if c.locals == nil {
		return false
	}
	x := c.locals.origin(l)
	return x != nil && x == c.locals.origin(r)
}

// isSlice reports whether t is a slice type, or a type parameter that only
// slice types satisfy.
func isSlice(t types.Type) bool {
	if t == nil {
		return false
	}
	p, ok := types.Unalias(t).(*types.TypeParam)
	if !ok {
		_, ok := t.Underlying().(*types.Slice)
		return ok
	}
	return onlySlices(p.Constraint())
}

// onlySlices reports whether every type of the constraint t's type set is a
// slice type, by one of its embedded elements.
func onlySlices(t types.Type) bool {
	switch u := t.(type) {
	case *types.Union:
		for i := range u.Len() {
			if !onlySlices(u.Term(i).Type()) {
				return false
			}
		}
		return u.Len() > 0
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return true
	case *types.Interface:
		for i := range u.NumEmbeddeds() {
			if onlySlices(u.EmbeddedType(i)) {
				return true
			}
		}
	}
	return false
}
