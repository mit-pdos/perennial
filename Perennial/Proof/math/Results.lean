/- Concrete consequences of the linked math specifications. -/
module

public import Perennial.Proof.math.Link

@[expose] public section

namespace Perennial.math

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode ieee754

theorem logDomain_fiveEighths : logDomain (W64 0x3fe4000000000000) := by
  exact ⟨⟨5/8, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

theorem portableLog_fiveEighths :
    portableLog (W64 0x3fe4000000000000) = W64 0xbfde148a1a2726ce := by decide +kernel

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- Exact bits of Go's Log(0.625), the call made by Log2(10). -/
theorem wp_Log_fiveEighths :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Log)) (Val #(W64 0x3fe4000000000000)))
    {{ RET #(W64 0xbfde148a1a2726ce); True }} := by
  iintro %Φ #Hpkg HΦ
  wp_apply wp_Log as %y %hy
  rw [hy logDomain_fiveEighths, portableLog_fiveEighths]
  iapply HΦ
  itrivial

end Perennial.math
