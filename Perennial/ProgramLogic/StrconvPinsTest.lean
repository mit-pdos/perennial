/-
The translated strconv.AppendBool, AppendInt and AppendUint call internal/strconv's functions of the
same names. Both bodies must be fixed by strconv.Assumptions.
-/
module

import Perennial.Code.strconv

namespace Perennial

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
variable [strconv.Assumptions]

example : ∃ body, FuncUnfold strconv.AppendBool [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendBool [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strconv.AppendInt [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendInt [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strconv.AppendUint [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold internal.strconv.AppendUint [] body := ⟨_, inferInstance⟩


end

end Perennial
