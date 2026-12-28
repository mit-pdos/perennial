/-
A map operation whose key has a part that cannot be hashed panics in Go, whatever the key's other parts
are: also after a `NaN`, at which `==` stops, also a lookup or a delete, and also in a nil or an empty map
(`map_keys.go`; its Go test sees the panics). A proof that such a function returns must fail:
`fail_if_success` errors if it goes through. Each comes with the same proof for a hashable key, which must
go through.
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.MapKeyBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.mit_pdos.perennial.goose.testdata.examples.semantics

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyInsertArray nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyInsertArray nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyInsertAnyArray nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyInsertAnyArray nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyInsertArrayField nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyInsertArrayField nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyInsertStruct nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyInsertStruct nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyInsertAnyStruct nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyInsertAnyStruct nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyLookupNil nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyLookupNil nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyDeleteNil nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyDeleteNil nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyLookupEmpty nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyLookupEmpty nan (interface.mkOk go.uint64 #n) := by map_key_fn

example (nan : w64) (_ : float64IsNaN nan = true) (s : GoSlice) : True := by
  fail_if_success
    have : MapKeyFnOk (GF := GF) mapKeyDeleteEmpty nan (interface.mkOk (go.SliceType go.int) #s) := by map_key_fn
  trivial
example (nan n : w64) : MapKeyFnOk (GF := GF) mapKeyDeleteEmpty nan (interface.mkOk go.uint64 #n) := by map_key_fn

-- the dynamic type is checked, also if the value has no parts
example (k : GoSlice) : True := by
  fail_if_success
    have : MapKeyInsertAnyOk (GF := GF) (interface.mkOk (go.SliceType go.int) #k) := by map_key_fn
  trivial
example (k : GoMap) : True := by
  fail_if_success
    have : MapKeyInsertAnyOk (GF := GF) (interface.mkOk (go.MapType go.int go.int) #k) := by map_key_fn
  trivial
example (sig : go.signature) (k : GoFunc) : True := by
  fail_if_success
    have : MapKeyInsertAnyOk (GF := GF) (interface.mkOk (go.FunctionType sig) #k) := by map_key_fn
  trivial
example (k : GoArray GoSlice 0) : True := by
  fail_if_success
    have : MapKeyInsertAnyOk (GF := GF) (interface.mkOk (go.ArrayType 0 (go.SliceType go.int)) #k) := by map_key_fn
  trivial
example (sig : go.signature) (k : GoArray GoFunc 0) : True := by
  fail_if_success
    have : MapKeyInsertAnyOk (GF := GF) (interface.mkOk (go.ArrayType 0 (go.FunctionType sig)) #k) := by map_key_fn
  trivial
example (k : cmpList) : True := by
  fail_if_success
    have : MapKeyInsertAnyOk (GF := GF) (interface.mkOk cmpList.ty #k) := by map_key_fn
  trivial

example : MapKeyInsertAnyOk (GF := GF) interface.nil := by map_key_fn
example (k : w64) : MapKeyInsertAnyOk (GF := GF) (interface.mkOk go.float64 #k) := by map_key_fn
example (k : GoArray GoInterface 0) : MapKeyInsertAnyOk (GF := GF) (interface.mkOk (go.ArrayType 0 go.any) #k) := by map_key_fn
example (k : Loc) : MapKeyInsertAnyOk (GF := GF) (interface.mkOk (go.PointerType (go.SliceType go.int)) #k) := by map_key_fn

-- slices, maps and functions are not flat keys
example (t : go.GoType) : True := by
  fail_if_success have : go.IsFlatKey (go.SliceType t) := inferInstance
  trivial
example (k v : go.GoType) : True := by
  fail_if_success have : go.IsFlatKey (go.MapType k v) := inferInstance
  trivial
example (sig : go.signature) : True := by
  fail_if_success have : go.IsFlatKey (go.FunctionType sig) := inferInstance
  trivial
example (t : go.GoType) : go.IsFlatKey (go.PointerType t) := inferInstance

end Perennial
