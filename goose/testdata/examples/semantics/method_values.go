package semantics

type savedReceiver struct{ x uint64 }

func (r savedReceiver) get() uint64 { return r.x }

func (r savedReceiver) put(p *uint64) { *p = r.x }

func (r savedReceiver) send(ch chan uint64) { ch <- r.x }

func (r *savedReceiver) ptrGet() uint64 { return r.x }

type savedGetter interface{ get() uint64 }

type savedEmbed struct{ savedReceiver }

type savedEmbedPtr struct{ *savedReceiver }

type savedEmbedInterface struct{ savedGetter }

type savedEmbedNested struct{ savedEmbedPtr }

func testMethodValueVar() bool {
	v := savedReceiver{x: 1}
	f := v.get
	v.x = 2
	return f() == 1
}

func testMethodValuePtr() bool {
	p := &savedReceiver{x: 1}
	f := p.get
	p.x = 2
	return f() == 1
}

func testMethodValuePtrMethod() bool {
	v := savedReceiver{x: 1}
	f := v.ptrGet
	v.x = 2
	return f() == 2
}

func testMethodValueEmbedded() bool {
	e := savedEmbed{savedReceiver{x: 1}}
	f := e.get
	g := e.ptrGet
	e.x = 2
	return f() == 1 && g() == 2
}

func testMethodValueEmbeddedPtr() bool {
	r := &savedReceiver{x: 1}
	e := savedEmbedPtr{r}
	f := e.get
	g := e.ptrGet
	e.savedReceiver = &savedReceiver{x: 3}
	r.x = 2
	return f() == 1 && g() == 2
}

func testMethodValueEmbeddedInterface() bool {
	e := savedEmbedInterface{savedReceiver{x: 1}}
	f := e.get
	e.savedGetter = savedReceiver{x: 2}
	return f() == 1
}

func testMethodValueEmbeddedNested() bool {
	e := savedEmbedNested{savedEmbedPtr{&savedReceiver{x: 1}}}
	f := e.ptrGet
	e.savedEmbedPtr = savedEmbedPtr{&savedReceiver{x: 2}}
	return f() == 1
}

// The interface value is saved, not what the pointer in it points to.
func testMethodValueInterfacePtr() bool {
	p := &savedReceiver{x: 1}
	var i savedGetter = p
	f := i.get
	p.x = 2
	return f() == 2
}

func savedEmbedPtrOf(r *savedReceiver) savedEmbedPtr {
	return savedEmbedPtr{r}
}

func testMethodValueNotAddressable() bool {
	r := &savedReceiver{x: 1}
	f := savedEmbedPtrOf(r).get
	g := savedEmbedPtrOf(r).ptrGet
	r.x = 2
	return f() == 1 && g() == 2
}

type savedEmbedAlias = *savedEmbed

func savedEmbedAliasOf(e *savedEmbed) savedEmbedAlias { return e }

func testMethodValueAlias() bool {
	e := &savedEmbed{savedReceiver{x: 1}}
	f := savedEmbedAliasOf(e).get
	g := savedEmbedAliasOf(e).ptrGet
	e.x = 2
	return f() == 1 && g() == 2 && savedEmbedAliasOf(e).x == 2
}

func deferPut(p *uint64) {
	v := savedReceiver{x: 1}
	defer v.put(p)
	v.x = 2
}

func testMethodValueDefer() bool {
	var out uint64
	deferPut(&out)
	return out == 1
}

func deferPutEmbedded(p *uint64) {
	e := savedEmbedPtr{&savedReceiver{x: 1}}
	defer e.put(p)
	e.savedReceiver = &savedReceiver{x: 2}
}

func testMethodValueDeferEmbeddedPtr() bool {
	var out uint64
	deferPutEmbedded(&out)
	return out == 1
}

func testMethodValueGo() bool {
	v := savedReceiver{x: 1}
	ch := make(chan uint64)
	go v.send(ch)
	v.x = 2
	return <-ch == 1
}

func testMethodValueRange() bool {
	vs := []savedReceiver{{x: 1}, {x: 2}, {x: 3}}
	var fs []func() uint64
	for _, v := range vs {
		fs = append(fs, v.get)
	}
	return len(fs) == 3 && fs[0]() == 1 && fs[1]() == 2 && fs[2]() == 3
}

// Making a method value with a value receiver from a nil pointer panics: f is
// never called. The model is stuck there (run-time panics are not recoverable),
// so this test and the next have no Lean proof.
func nilPtrMethodValue() (ok bool) {
	made := false
	defer func() {
		ok = recover() != nil && !made
	}()
	var p *savedReceiver
	f := p.get
	made = true
	_ = f
	return false
}

func testMethodValueNilPtr() bool {
	return nilPtrMethodValue()
}

func nilEmbeddedPtrMethodValue() (ok bool) {
	made := false
	defer func() {
		ok = recover() != nil && !made
	}()
	var e savedEmbedPtr
	f := e.get
	made = true
	_ = f
	return false
}

func testMethodValueNilEmbeddedPtr() bool {
	return nilEmbeddedPtrMethodValue()
}
