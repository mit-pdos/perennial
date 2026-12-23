/-
The translated strconv.AppendBool calls internal/strconv.AppendBool. Both
bodies must be fixed by strconv.Assumptions.
-/
module

import Perennial.Code.strconv

namespace Perennial

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
variable [strconv.Assumptions]

example : ∃ body, FuncUnfold strconv.AppendBool [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendBool [] body := ⟨_, inferInstance⟩


end

end Perennial
