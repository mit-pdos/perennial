/- Bit-level decomposition of finite normal binary64 inputs. -/
module

public import Perennial.Spec.math.normalize

@[expose] public section

namespace Perennial.math

open ieee754

def normal64 (x : w64) : Prop :=
  float64Eq x (W64 0) = false ∧ binary64.decode x ≠ .inf false ∧
    binary64.decode x ≠ .inf true ∧ float64IsNaN x = false ∧ needsNormalization x = false

def frexpResult (x fr e : w64) : Prop :=
  normal64 x →
    fr = ((x &&& ~~~W64 9218868437227405312) ||| W64 4602678819172646912) ∧
    e = ((x >>> 52) &&& W64 2047) - W64 1023 + W64 1

end Perennial.math
