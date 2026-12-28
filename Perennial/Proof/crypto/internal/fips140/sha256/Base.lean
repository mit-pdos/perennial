/- Package state for Go's `crypto/internal/fips140/sha256`. -/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Code.crypto.internal.fips140.sha256
public import Perennial.GeneratedProof.crypto.internal.fips140.sha256
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.crypto.internal.fips140.Base
public import Perennial.Proof.crypto.internal.fips140deps.byteorder.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.hash.Base
public import Perennial.Proof.math.bits.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.internal.fips140.sha256

/-- The array literal stored in the read-only package global `_K`. -/
def roundConstants : GoArray w32 64 := array.mk 64
  [W32 0x428a2f98, W32 0x71374491, W32 0xb5c0fbcf, W32 0xe9b5dba5,
   W32 0x3956c25b, W32 0x59f111f1, W32 0x923f82a4, W32 0xab1c5ed5,
   W32 0xd807aa98, W32 0x12835b01, W32 0x243185be, W32 0x550c7dc3,
   W32 0x72be5d74, W32 0x80deb1fe, W32 0x9bdc06a7, W32 0xc19bf174,
   W32 0xe49b69c1, W32 0xefbe4786, W32 0x0fc19dc6, W32 0x240ca1cc,
   W32 0x2de92c6f, W32 0x4a7484aa, W32 0x5cb0a9dc, W32 0x76f988da,
   W32 0x983e5152, W32 0xa831c66d, W32 0xb00327c8, W32 0xbf597fc7,
   W32 0xc6e00bf3, W32 0xd5a79147, W32 0x06ca6351, W32 0x14292967,
   W32 0x27b70a85, W32 0x2e1b2138, W32 0x4d2c6dfc, W32 0x53380d13,
   W32 0x650a7354, W32 0x766a0abb, W32 0x81c2c92e, W32 0x92722c85,
   W32 0xa2bfe8a1, W32 0xa81a664b, W32 0xc24b8b70, W32 0xc76c51a3,
   W32 0xd192e819, W32 0xd6990624, W32 0xf40e3585, W32 0x106aa070,
   W32 0x19a4c116, W32 0x1e376c08, W32 0x2748774c, W32 0x34b0bcb5,
   W32 0x391c0cb3, W32 0x4ed8aa4a, W32 0x5b9cca4f, W32 0x682e6ff3,
   W32 0x748f82ee, W32 0x78a5636f, W32 0x84c87814, W32 0x8cc70208,
   W32 0x90befffa, W32 0xa4506ceb, W32 0xbef9a3f7, W32 0xc67178f2]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.sha256.Assumptions]

/-- The global array remains available to all digest operations after initialization. -/
abbrev isInit : IProp GF :=
  iprop(globalAddr _K ↦□ roundConstants)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.internal.fips140.sha256 :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.internal.fips140.sha256 :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140.sha256 ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.crypto.internal.fips140.sha256

end defs

end crypto.internal.fips140.sha256

end Perennial
