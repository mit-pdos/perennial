/- The two paths through Go's binary logarithm. -/
module

public import Perennial.Proof.math.PortableLog

@[expose] public section

namespace Perennial.math

/-- Powers of two use just the exponent. Otherwise Log2 multiplies the
logarithm of the normalized fraction by the rounded reciprocal of ln(2)
and adds the exponent, with a separate binary64 rounding at each step. -/
def log2Result (x y : w64) : Prop :=
  normal64 x →
    if float64Eq (logFraction x) (W64 0x3fe0000000000000) then
      y = int64ToFloat64 (logExponent x - W64 1)
    else logDomain (logFraction x) →
      ∃ p, float64Encodes (float64Mul (portableLog (logFraction x)) (W64 4609176140021203710)) p ∧
        float64Encodes (float64Add p (int64ToFloat64 (logExponent x))) y

end Perennial.math
