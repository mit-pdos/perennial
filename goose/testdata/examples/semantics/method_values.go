package semantics

type savedReceiver struct{ x uint64 }

func (r savedReceiver) get() uint64 { return r.x }

func (r savedReceiver) put(p *uint64) { *p = r.x }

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
