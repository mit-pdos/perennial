/-
The translated reflectlite.Value.assignTo and reflectlite.elem call
rtype.String to build the message of a panic. Its body, and the pointer
wrapper's, must be fixed by internal.reflectlite.Assumptions.
-/
module

import Perennial.Code.internal.reflectlite

namespace Perennial

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
variable [internal.reflectlite.Assumptions]

example : ∃ body, MethodUnfold internal.reflectlite.rtype.ty go!"String" body :=
  ⟨_, inferInstance⟩
example : ∃ body,
    MethodUnfold (go.GoType.PointerType internal.reflectlite.rtype.ty) go!"String" body :=
  ⟨_, inferInstance⟩


end

end Perennial
