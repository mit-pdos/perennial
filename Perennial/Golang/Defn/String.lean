/-
String conversions are implemented by the
Go model `github.com/mit-pdos/perennial/goose/model/strings`, whose generated
translation lives in namespace `github_com.mit_pdos.perennial.goose.model.strings`.
-/
module

public import Perennial.Golang.Defn.Loop
public import Perennial.Golang.Defn.Assume
public import Perennial.Golang.Defn.Predeclared
public import Perennial.Code.github_com.mit_pdos.perennial.goose.model.strings

@[expose] public section

namespace Perennial

namespace string
section goose_lang
variable [GooseExts] [GoGlobalContext]

/-- Reads `rem` bytes starting at `p`, leaving each byte cell permanently read-locked via `StartRead`,
and collects them into a `GoString`. -/
noncomputable def unsafeRead : val :=
  rec: "go" "arg" :=
    let: ("p", "rem") := "arg" in
    if: "rem" ≤⟨go.int64⟩ #(W64 0) then #([] : GoString)
    else
      let: "b" := StartRead "p" in
      let: "s" := InternalByteToString "b" in
      "s" +⟨go.string⟩
        ("go" ("p" +⟨go.PointerType go.uint8⟩ #(W64 1), "rem" -⟨go.int64⟩ #(W64 1)))

end goose_lang
end string

attribute [irreducible] string.unsafeRead

namespace go

/-- Lexicographic order on byte strings, comparing bytes by `uint.Z`. -/
def GoStringLt : GoString → GoString → Prop :=
  List.Lex (fun (x y : w8) => uint.Z x < uint.Z y)

instance goStringLt_dec : DecidableRel GoStringLt :=
  fun x y => inferInstanceAs (Decidable (List.Lex _ x y))

example :
    ¬ GoStringLt go!"" go!"" ∧
    GoStringLt go!"" go!"a" ∧
    ¬ GoStringLt go!"a" go!"" ∧
    ¬ GoStringLt go!"ab" go!"a" ∧
    GoStringLt go!"ab" go!"b" := by
  decide

def GoStringLe (x y : GoString) : Prop :=
  x = y ∨ GoStringLt x y

instance goStringLe_dec : DecidableRel GoStringLe :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ GoStringLt x y))

section defs
variable [GooseExts] [GoLocalContext] [GoGlobalContext]
open github_com.mit_pdos.perennial.goose.model

class StringSemantics [GoSemanticsFunctions] : Prop where
  [package_sem : strings.Assumptions]

  internal_string_len_step (s : GoString) :
    ⟦InternalStringLen, #s⟧ ⤳ (if (s.length : Int) ≤ maxAddr then
                                  (Val #(W64 s.length))
                                else AngelicExit #())

  string_len_unfold {t : go.GoType} [t ↓u go.string] : FuncUnfold go.len [t]
    (λ: "s", InternalStringLen "s" : val)

  string_index (s : GoString) (i : w64) :
    ⟦Index go.string, (#s, #i)⟧ ⤳[under]
    (match (if 0 ≤ sint.Z i then s[sint.nat i]? else none) with
     | some b => #b
     | _ => Panic "index out of bounds")

  string_slice (s : GoString) (low high : w64) :
    ⟦Slice go.string, (#s, #low, #high)⟧ ⤳[under]
    (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ s.length then
       #((s.drop (sint.nat low)).take (sint.nat high - sint.nat low))
     else Panic "slice bounds out of range")

  convert_byte_to_string (c : w8) :
    ⟦Convert go.byte go.string, #c⟧ ⤳[under] #(go.runeString (uint.Z c))

  convert_rune_to_string (r : w32) :
    ⟦Convert go.rune go.string, #r⟧ ⤳[under] #(go.runeString (sint.Z r))

  convert_bytes_to_string {from_ elem_type to : go.GoType}
    [from_ ↓u go.SliceType elem_type] [elem_type ↓u go.byte] [to ↓u go.string] (v : val) :
    ⟦Convert from_ to, v⟧ ⤳[internal] (@! strings.ByteSliceToString v)

  convert_string_to_bytes {from_ to elem_type : go.GoType}
    [from_ ↓u go.string] [to ↓u go.SliceType elem_type] [elem_type ↓u go.byte] (v : val) :
    ⟦Convert from_ to, v⟧ ⤳[internal] (@! strings.StringToByteSlice v)

  lt_string (x y : GoString) :
    ⟦GoOp GoLt go.string, (#x, #y)⟧ ⤳[under] #(decide (GoStringLt x y))

  le_string (x y : GoString) :
    ⟦GoOp GoLe go.string, (#x, #y)⟧ ⤳[under] #(decide (GoStringLe x y))

  gt_string (x y : GoString) :
    ⟦GoOp GoGt go.string, (#x, #y)⟧ ⤳[under] #(decide (GoStringLt y x))

  ge_string (x y : GoString) :
    ⟦GoOp GoGe go.string, (#x, #y)⟧ ⤳[under] #(decide (GoStringLe y x))

  internal_byte_to_string (b : w8) :
    ⟦InternalByteToString, #b⟧ ⤳ #([b] : GoString)

  /-- `unsafe.String(ptr, len)`: checks negative length, zero length (returning `""` even for nil
  `ptr`), nil `ptr` with nonzero length, and 64-bit address-space overflow (`2^64 < l.addr + n`),
  matching `runtime.unsafestring`. Departs from Go by eagerly reading and permanently freezing `n`
  backing bytes at call time via `StartRead`, so calls over unallocated or non-byte cells or later
  writes to those bytes get stuck (making the model less defined than Go, never different). -/
  internal_unsafe_string (l : Loc) (n : w64) :
    ⟦InternalUnsafeString, (#l, #n)⟧ ⤳
      (if sint.Z n < 0 then Panic "unsafe.String: len out of range"
       else if sint.Z n = 0 then #([] : GoString)
       else if l = null then Panic "unsafe.String: ptr is nil and len is not zero"
       else if 2 ^ 64 < l.addr + sint.Z n then Panic "unsafe.String: len out of range"
       else string.unsafeRead (Val (PairV #l #n)))

  string_unfold (it : go.GoType) [IsInteger it] :
    FuncUnfold «unsafe».String [it]
      (λ: "p" "n", InternalUnsafeString ("p", Convert it go.int64 "n") : val)

attribute [instance] StringSemantics.package_sem StringSemantics.internal_string_len_step
  StringSemantics.string_len_unfold StringSemantics.string_index StringSemantics.string_slice
  StringSemantics.convert_byte_to_string StringSemantics.convert_rune_to_string
  StringSemantics.convert_bytes_to_string
  StringSemantics.convert_string_to_bytes StringSemantics.lt_string StringSemantics.le_string
  StringSemantics.gt_string StringSemantics.ge_string
  StringSemantics.internal_byte_to_string StringSemantics.internal_unsafe_string
  StringSemantics.string_unfold
export StringSemantics (internal_string_len_step string_len_unfold string_index string_slice
  convert_byte_to_string convert_rune_to_string convert_bytes_to_string convert_string_to_bytes
  lt_string le_string
  gt_string ge_string internal_byte_to_string internal_unsafe_string
  string_unfold)

end defs
end go

namespace string
section goose_lang
variable [GooseExts] [GoGlobalContext]
open github_com.mit_pdos.perennial.goose.model

noncomputable def forRange : val :=
  λ: "s" "body",
  let: "i" := GoAlloc go.int #(W64 0) in
  for: (λ: <>, (![go.int] "i") <⟨go.int⟩ (FuncResolve go.len [go.string]) #() "s") ;
                      (λ: <>, #()) :=
    (λ: <>, let: "k" := ![go.int] "i" in
       let: ("r", "next") := FuncResolve strings.DecodeRune [] #() "s" "k" in
       "i" <-[go.int] "next" ;;
       "body" "k" "r")

end goose_lang
end string

attribute [irreducible] string.forRange

end Perennial
