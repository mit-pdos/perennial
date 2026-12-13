/-
How goose names things in Lean (`goose/glang/lean.go`, `goose/glang/syntax.go`): a port of
`ToIdent`, `LeanQuoteComponent`, `LeanQuote`, `LeanIdent` (for plain names) and
`LeanNamespace`, with goose's lists of the Lean keywords and of the names goose emits
unqualified. The lists are copied from the Go sources; keep them in sync.
-/
module

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose.Naming

/-- `LeanKeywords` -/
def keywords : List String :=
  ["Prop", "RET", "Sort", "StateRefT", "Type", "WP", "abbrev", "add_decl_doc", "alias", "as",
   "assert_not_exists", "assert_not_imported", "assumeInstancesCommuteDummy", "at",
   "attribute", "aux_def", "axiom", "bif", "binder_predicate", "break", "builtin_cbv_simproc",
   "builtin_cbv_simproc_decl", "builtin_dsimproc", "builtin_dsimproc_decl",
   "builtin_grind_propagator", "builtin_initialize", "builtin_simproc", "builtin_simproc_decl",
   "by", "by_elab", "calc", "catch", "cbv_eval", "cbv_simproc", "cbv_simproc_decl", "class",
   "coinductive", "coinductive_fixpoint", "continue", "dbg_trace",
   "declare_bitwise_int_theorems", "declare_bitwise_uint_theorems",
   "declare_command_config_elab", "declare_command_config_elab_legacy", "declare_config_elab",
   "declare_config_elab_legacy", "declare_core_config_elab", "declare_eval_bin",
   "declare_eval_bin_bitwise", "declare_eval_bin_bool_pred", "declare_int_theorems",
   "declare_simp_like_tactic", "declare_sint_simprocs", "declare_syntax_cat",
   "declare_term_config_elab", "declare_uint_simprocs", "declare_uint_theorems",
   "decreasing_by", "def", "def_eval_config_item", "def_wanted", "delab_rule",
   "deprecated_module", "deprecated_syntax", "deriving", "do", "docs_to_verso", "dsimproc",
   "dsimproc_decl", "elab", "elab_rules", "elab_stx_quot", "else", "end", "eval_prec",
   "eval_prio", "example", "exists", "export", "extends", "finally", "for", "forall", "from",
   "fun", "generalizing", "gives", "grind_annotated", "grind_pattern", "grind_propagator",
   "have", "haveI", "hiding", "idbg", "if", "import", "in", "include", "include_str",
   "inductive", "inductive_fixpoint", "inferInstanceAs", "infix", "infixl", "infixr",
   "init_grind_norm", "init_quot", "initialize", "instance", "instance_wanted",
   "leading_parser", "let", "letI", "let_delayed", "let_expr", "let_fun", "let_tmp",
   "library_note", "local", "logNamedError", "logNamedErrorAt", "logNamedWarning",
   "logNamedWarningAt", "macro", "macro_rules", "match", "match_expr", "matches", "max_prec",
   "meta", "mod_cast", "mut", "mutual", "namespace", "nat_lit", "no_index", "nofun", "nomatch",
   "noncomputable", "nonrec", "norm_cast_add_elim", "notation", "omit", "opaque", "open",
   "partial", "partial_fixpoint", "postfix", "prefix", "private", "proof_wanted", "protected",
   "public", "recommended_spelling", "register_builtin_option", "register_error_explanation",
   "register_grind_attr", "register_label_attr", "register_linter_set", "register_option",
   "register_parser_alias", "register_simp_attr", "register_sym_dsimp", "register_sym_simp",
   "register_sym_simp_attr", "register_tactic_tag", "renaming", "repeat", "reprove", "return",
   "run_cmd", "run_elab", "run_meta", "scoped", "seal", "section", "semiOutParamIPM",
   "set_library_suggestions", "set_option", "show", "show_panel_widgets", "show_term",
   "show_term_elab", "simproc", "simproc_decl", "sorry", "structure", "suffices", "syntax",
   "tactic_alt", "tactic_extension", "tactic_name", "tactic_tag", "termination_by",
   "test_extern", "then", "theorem", "theorem_wanted", "throwError", "throwErrorAt",
   "throwIPMError", "throwIPMErrorAt", "throwNamedError", "throwNamedErrorAt",
   "trailing_parser", "try", "unif_hint", "universe", "unless", "unlock_limits", "unsafe",
   "unseal", "until", "using", "variable", "where", "while", "with", "with_annotate_term",
   "with_weak_namespace", "without_expected_type", "Π", "Σ", "λ"]

/-- `primedNames`, then `LeanShadowNames`: a Go identifier with one of these names gets a `'`. -/
def primedNames : List String :=
  ["Set", "Type", "is", "as", "mod", "match", "lookup", "list", "True", "False", "val",
   "go_string", "deferType", "GoAlloc", "GoZeroVal", "UntypedNil", "GlobalVarAddr", "None",
   "Some", "KeyedElement", "CompositeLiteral", "LiteralValue", "ElementLiteralValue",
   "KeyField", "KeyExpression", "KeyInteger", "KeyLiteralValue", "FuncResolve",
   "MethodResolve", "StructFieldGet", "StructFieldRef", "FullSlice", "Slice", "IndexRef",
   "Index", "TypeAssert", "TypeAssert2", "Convert", "SelectStmt", "Fst", "Snd", "W64", "W32",
   "W16", "W8", "w64", "w32", "w16", "w8", "Val", "Var", "Rec", "App", "If", "Pair", "Fst",
   "Snd", "Fork", "Lam", "Let", "Seq", "LamV", "RecV", "PairV", "LitV", "BAnon", "BNamed",
   "GoInstruction", "GoOp", "GoUnOp", "GoLoad", "GoStore", "GoAlloc", "GoZeroVal",
   "FuncResolve", "MethodResolve", "StructFieldGet", "StructFieldRef", "StructFieldSet",
   "GlobalVarAddr", "Index", "IndexRef", "Slice", "FullSlice", "TypeAssert", "TypeAssert2",
   "Convert", "CompositeLiteral", "SelectStmt", "LiteralValue", "KeyedElement", "KeyField",
   "KeyInteger", "KeyExpression", "KeyLiteralValue", "ElementExpression",
   "ElementLiteralValue", "SelectStmtClauses", "CommClause", "SendCase", "RecvCase",
   "UntypedNil", "into_val", "exception_seq", "do_execute", "do_return", "exception_do",
   "do_break", "do_continue", "do_for", "wrap_defer", "deferType", "none", "some", "W64",
   "W32", "W16", "W8", "w64", "w32", "w16", "w8", "Int", "Bool", "Unit", "List", "go_string",
   "val", "loc", "slice", "array", "chan", "interface", "func", "pkg_id", "under",
   "FuncUnfold", "MethodUnfold", "TypeRepr", "EqualsUnfold", "ZeroVal", "zero_val_def",
   "PkgInfo", "GoEquals", "GoLt", "GoLe", "GoGt", "GoGe", "GoPlus", "GoSub", "GoMul", "GoDiv",
   "GoRemainder", "GoAnd", "GoOr", "GoXor", "GoBitClear", "GoShiftl", "GoShiftr", "GoPos",
   "GoNeg", "GoNot", "GoComplement", "struct_field_ref", "intoVal", "exceptionSeq",
   "doExecute", "doReturn", "exceptionDo", "doBreak", "doContinue", "doFor", "catchBreak",
   "wrapDefer", "wrapDeferRecover", "recoverPanic", "GoString", "Loc", "zeroValDef",
   "structFieldRef"]

/-- `ToIdent`: `s` with a `'` if its last component would clash with a keyword or a name
goose emits unqualified. -/
def toIdent (s : String) : String :=
  let base := match s.splitOn "." with
    | [] => s
    | cs => cs.getLast!
  if primedNames.contains base then s ++ "'" else s

def identFirst (c : Char) : Bool := c == '_' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def identRest (c : Char) : Bool :=
  identFirst c || c == '\'' || c == '!' || c == '?' || ('0' ≤ c && c ≤ '9')

/-- `LeanQuoteComponent` -/
def quoteComponent (s : String) : String :=
  if s == "" || s.startsWith "«" then s
  else
    let ok := s != "_" && !keywords.contains s &&
      (match s.toList with
       | [] => false
       | c :: cs => identFirst c && cs.all identRest)
    if ok then s else "«" ++ s ++ "»"

/-- `LeanQuote`: quote each `.`-separated component. -/
def quote (s : String) : String := ".".intercalate ((s.splitOn ".").map quoteComponent)

/-- `LeanIdent` of a plain (unencoded) name. -/
def ident (s : String) : String := quote (toIdent s)

/-- `GoPathToIdentPath` -/
def goPathToIdentPath (p : String) : String := (p.replace "." "_").replace "-" "_"

/-- `LeanNamespace`: the namespace of the translation of the package `path`. -/
def namespace_ (path : String) : String := quote ((goPathToIdentPath path).replace "/" ".")

/-- `pkgRef`: the rooted name of the namespace of the package `path`, unquoted (it is quoted
where it is printed, as part of a longer name). -/
def pkgRef (path : String) : String :=
  "_root_.Perennial." ++ (goPathToIdentPath path).replace "/" "."


/-! ### The rest of `LeanIdent`, string literals and module names (`goose/glang/lean.go`) -/

/-- The lowercase hexadecimal digits of `n` (at most `fuel` of them), before `acc`. -/
def hexDigits : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := n % 16
    let acc := Char.ofNat (if d < 10 then 48 + d else 87 + d) :: acc
    if n < 16 then acc else hexDigits fuel (n / 16) acc

/-- `fmt.Sprintf("%x", n)` -/
def hexStr (n : Nat) : String := String.ofList (hexDigits (n + 1) n [])

/-- `fmt.Sprintf("%02x", n)`, for `n < 256` -/
def hex2 (n : Nat) : String := if n < 16 then "0" ++ hexStr n else hexStr n

/-- `LeanRawString`: a Lean string literal of `s`, with goose's escapes. -/
def rawString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    let r := c.toNat
    if c == '\\' then "\\\\"
    else if c == '"' then "\\\""
    else if c == '\n' then "\\n"
    else if c == '\t' then "\\t"
    else if c == '\r' then "\\r"
    else if r < 0x20 || r == 0x7f then "\\x" ++ hex2 r
    else if r ≥ 0x80 && (r < 0xa0 || r == 0x2028 || r == 0x2029 || r == 0xfeff) then
      "\\u{" ++ hexStr r ++ "}"
    else c.toString) ++ "\""

/-- `LeanStringLit` of a Lean (UTF-8) string: `go!"..."`. -/
def goStringLit (s : String) : String := "go!" ++ rawString s

/-- `strings.TrimSuffix`, and whether the suffix was there. -/
def cutSuffix (s suffix : String) : Option String :=
  if s.endsWith suffix then some (s.dropEnd suffix.length).toString else none

/-- `leanEncoded`: the Lean form of the suffix encodings of generated names (`X'underlying` is
`X.underlying`, `X'fds` `X.fields`, `X'fds_unsealed` `X.fieldsUnsealed`, `X'init` `X.init`,
`X_Assumptions` `X.TypeAssumptions`). -/
def encoded? (s : String) : Option String :=
  let parts := s.splitOn "."
  let last := parts.getLast!
  let pre := ".".intercalate parts.dropLast
  let enc (suffix repl : String) : Option String :=
    if last != suffix then (cutSuffix last suffix).map fun b => quoteComponent b ++ "." ++ repl
    else none
  let r := (enc "'underlying" "underlying").orElse fun _ =>
    (enc "'fds_unsealed" "fieldsUnsealed").orElse fun _ =>
    (enc "'fds" "fields").orElse fun _ =>
    (enc "'init" "init").orElse fun _ =>
    (enc "_Assumptions" "TypeAssumptions")
  r.map fun r => if parts.length > 1 then quote pre ++ "." ++ r else r

/-- `leanConstructors`, then `leanRenames`. -/
def renamed? (s : String) : Option String :=
  match s with
  | "go.Named" => "go.GoType.Named" | "go.ArrayType" => "go.GoType.ArrayType"
  | "go.StructType" => "go.GoType.StructType" | "go.PointerType" => "go.GoType.PointerType"
  | "go.FunctionType" => "go.GoType.FunctionType"
  | "go.InterfaceType" => "go.GoType.InterfaceType" | "go.SliceType" => "go.GoType.SliceType"
  | "go.MapType" => "go.GoType.MapType" | "go.ChannelType" => "go.GoType.ChannelType"
  | "go.UntypedType" => "go.GoType.UntypedType" | "go.sendrecv" => "go.ChanDir.sendrecv"
  | "go.sendonly" => "go.ChanDir.sendonly" | "go.recvonly" => "go.ChanDir.recvonly"
  | "go.FieldDecl" => "go.field_decl.FieldDecl"
  | "go.EmbeddedField" => "go.field_decl.EmbeddedField"
  | "go.Signature" => "go.signature.Signature" | "go.MethodElem" => "go.InterfaceElem.MethodElem"
  | "go.TypeElem" => "go.InterfaceElem.TypeElem" | "go.TypeTerm" => "go.type_term.TypeTerm"
  | "go.TypeTermUnderlying" => "go.type_term.TypeTermUnderlying"
  | "go_string" => "GoString" | "loc" => "Loc" | "go.type" => "go.GoType"
  | "exception_do" => "exceptionDo" | "zero_val_def" => "zeroValDef"
  | "struct_field_ref" => "structFieldRef" | "go.untyped_bool" => "go.untypedBool"
  | "go.untyped_int" => "go.untypedInt" | "go.untyped_float" => "go.untypedFloat"
  | "go.untyped_rune" => "go.untypedRune" | "go.untyped_string" => "go.untypedString"
  | "go.untyped_nil" => "go.untypedNil"
  | _ => none

/-- `LeanIdent`: a (possibly qualified, possibly encoded) name of a term. -/
def leanIdent (s : String) : String :=
  match encoded? s with
  | some r => r
  | none => match renamed? s with
    | some r => r
    | none => quote (toIdent s)

/-- `LeanEncodedName` -/
def encodedName (s : String) : String := (encoded? s).getD (quote s)

/-- `LeanTypeDesc`: the descriptor `T.ty` of the named type `name`. -/
def typeDesc (name : String) : String := leanIdent name ++ ".ty"

/-- `LeanRootOf`: the Lean module root of the translation of package `path`, given goose's
`-lean-root` mappings: that of the longest prefix, else `Perennial`. -/
def rootOf (roots : List (String × String)) (path : String) : String :=
  (roots.foldl (fun (acc : String × Nat × Bool) (pr : String × String) =>
    let (pre, r) := pr
    if (path == pre || path.startsWith (pre ++ "/")) && (!acc.2.2 || pre.length > acc.2.1) then
      (r, pre.length, true)
    else acc) ("Perennial", 0, false)).1

/-- `LeanRootPrefix` -/
def rootPrefix (roots : List (String × String)) (path : String) : String :=
  let r := rootOf roots path
  if r == "" then "" else r ++ "."

/-- `LeanModule` -/
def module_ (root path : String) : String := root ++ "." ++ namespace_ path

/-- `LeanPkgId` -/
def pkgId (path : String) : String := "pkg_id." ++ namespace_ path

/-- `indent`: every line but the first and the empty ones indented by `n` spaces. -/
def indent (n : Nat) (s : String) : String :=
  let sp := String.ofList (List.replicate n ' ')
  match s.splitOn "\n" with
  | [] => s
  | l :: ls => "\n".intercalate (l :: ls.map fun l => if l == "" then l else sp ++ l)

/-- `leanComment`: a doc comment of `c` (nothing if empty). -/
def comment (c : String) : String :=
  if c == "" then "" else
    "/-- " ++ indent 4 ((c.replace "-/" "- /").replace "/-" "/ -") ++ " -/\n"

end Perennial.Goose.Naming
