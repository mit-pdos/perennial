/-
The translated fmt.pp.printValue and fmt.getField resolve pointer methods
on reflect.Value. Both the wrappers and the value methods they dispatch
to must be fixed by fmt.Assumptions, as must internal/fmtsort.Sort.
-/
module

import Perennial.Code.fmt

namespace Perennial

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
variable [fmt.Assumptions]

private abbrev pinned (name : GoString) : Prop :=
  (∃ body, MethodUnfold (go.GoType.PointerType reflect.Value.ty) name body) ∧
  (∃ body, MethodUnfold reflect.Value.ty name body)

example : pinned go!"Bytes" := ⟨⟨_, inferInstance⟩, ⟨_, inferInstance⟩⟩
example : pinned go!"Complex" := ⟨⟨_, inferInstance⟩, ⟨_, inferInstance⟩⟩
example : pinned go!"Field" := ⟨⟨_, inferInstance⟩, ⟨_, inferInstance⟩⟩
example : pinned go!"Float" := ⟨⟨_, inferInstance⟩, ⟨_, inferInstance⟩⟩
example : pinned go!"NumField" := ⟨⟨_, inferInstance⟩, ⟨_, inferInstance⟩⟩
example : ∃ body, FuncUnfold internal.fmtsort.«Sort» [] body := ⟨_, inferInstance⟩

end

end Perennial
