/-
`goose_derive tr`: declare a package's generated code from its translation.

`tr` names a constant of type `Perennial.Goose.Out.Package`, the translation of a Go
package (Lean goose's output, a plain data value). The command evaluates it and
elaborates the declarations of `Emit.package` (`Perennial/Goose/Emit.lean`): those the Go
translator writes for the package, each followed by the theorem that ties it to `tr`.
The value is the source of truth; the declarations are derived from it, and the
theorems are checked by the kernel, so a declaration that did not follow from `tr`
would not build.
-/
module

public import Perennial.Goose.Emit
public import Perennial.Goose.Denote
public import Perennial.Goose.KernelRfl
public import Lean.Elab.Command
public meta import Perennial.Goose.Emit
public meta import Lean.Elab.Command

public section

namespace Perennial.Goose

open Lean Elab Command

/-- Elaborate the Lean command written as `s`. -/
meta def elabCommandText (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s "<goose_derive>" with
  | .ok stx => elabCommand stx
  | .error e => throwError "goose_derive: cannot parse{indentD s}\n{e}"

/-- `goose_derive tr`: declare the generated code of the translation `tr`. -/
elab "goose_derive " tr:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload tr
  let p ← liftTermElabM <| unsafe Meta.evalExpr Out.Package (mkConst ``Out.Package) (mkConst n)
  for c in Emit.package p ("_root_." ++ n.toString) do
    elabCommandText c

/-- `#goose_derive_print tr`: print the commands `goose_derive tr` elaborates. -/
elab "#goose_derive_print " tr:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload tr
  let p ← liftTermElabM <| unsafe Meta.evalExpr Out.Package (mkConst ``Out.Package) (mkConst n)
  logInfo ("\n\n".intercalate (Emit.package p ("_root_." ++ n.toString)))

end Perennial.Goose
