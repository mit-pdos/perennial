/-
strings.TrimSpace calls TrimFunc and TrimRightFunc, which call lastIndexFunc and unicode/utf8's
decoders; io.Discard's value has the methods Write and WriteString. The bodies must be fixed by
strings.Assumptions and io.Assumptions.
-/
module

import Perennial.Code.strings
import Perennial.Code.io

namespace Perennial

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

section
variable [strings.Assumptions]

example : ∃ body, FuncUnfold strings.TrimSpace [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strings.TrimFunc [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strings.TrimLeftFunc [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strings.TrimRightFunc [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold strings.lastIndexFunc [] body := ⟨_, inferInstance⟩
example : ∃ body, FuncUnfold unicode.utf8.DecodeLastRuneInString [] body := ⟨_, inferInstance⟩
end

section
variable [io.Assumptions]

example : ∃ body, MethodUnfold io.discard.ty go!"Write" body := ⟨_, inferInstance⟩
example : ∃ body, MethodUnfold io.discard.ty go!"WriteString" body := ⟨_, inferInstance⟩
end

end

end Perennial
