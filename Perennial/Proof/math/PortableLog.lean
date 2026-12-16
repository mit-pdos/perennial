/- The binary64 algorithm of Go's math/log.go. -/
module

public import Perennial.Proof.math.Fraction

@[expose] public section

namespace Perennial.math
open ieee754

def logFraction (x : w64) : w64 :=
  (x &&& ~~~W64 0x7ff0000000000000) ||| W64 0x3fe0000000000000

def logExponent (x : w64) : w64 :=
  ((x >>> 52) &&& W64 2047) - W64 1023 + W64 1

/-- Positive normal inputs. The portable reduction also works at the comparison boundary. -/
def portableLogDomain (x : w64) : Prop :=
  ∃ m, binary64.decode x = .finite false m ∧ pow2 (-1022) ≤ m

/-- The amd64 overlay excludes equality at the rounded sqrt(2)/2 threshold. -/
def logDomain (x : w64) : Prop :=
  portableLogDomain x ∧ float64Eq (logFraction x) (W64 0x3fe6a09e667f3bcd) = false

namespace LogEval

/-- Select the unique encoding of a non-NaN. The proofs bound every intermediate
result on the specified domain, so the default is unreachable there. -/
def bits (d : FloatValue) : w64 := (binary64.encode d).getD 0

def reduce (fr : w64) : Bool :=
  float64Leb fr (W64 0x3fe6a09e667f3bcd) && !float64Eq fr (W64 0x3fe6a09e667f3bcd)

local infixl:65 " +ᶠ " => fun x y => bits (float64Add x y)
local infixl:65 " -ᶠ " => fun x y => bits (float64Sub x y)
local infixl:70 " *ᶠ " => fun x y => bits (float64Mul x y)
local infixl:70 " /ᶠ " => fun x y => bits (float64Div x y)

/-- The constants and operation order of the portable log, including separate
rounding at each multiplication and addition. -/
def evaluate (fr ki : w64) : w64 :=
  let f := fr -ᶠ W64 0x3ff0000000000000
  let k := int64ToFloat64 ki
  let s := f /ᶠ (W64 0x4000000000000000 +ᶠ f)
  let s2 := s *ᶠ s
  let s4 := s2 *ᶠ s2
  let t1 := s2 *ᶠ (W64 0x3fe5555555555593 +ᶠ s4 *ᶠ (W64 0x3fd2492494229359 +ᶠ
    s4 *ᶠ (W64 0x3fc7466496cb03de +ᶠ s4 *ᶠ W64 0x3fc2f112df3e5244)))
  let t2 := s4 *ᶠ (W64 0x3fd999999997fa04 +ᶠ s4 *ᶠ (W64 0x3fcc71c51d8e78af +ᶠ
    s4 *ᶠ W64 0x3fc39a09d078c69f))
  let r := t1 +ᶠ t2
  let hfsq := W64 0x3fe0000000000000 *ᶠ f *ᶠ f
  k *ᶠ W64 0x3fe62e42fee00000 -ᶠ
    ((hfsq -ᶠ (s *ᶠ (hfsq +ᶠ r) +ᶠ k *ᶠ W64 0x3dea39ef35793c76)) -ᶠ f)

end LogEval

open LogEval in
def portableLog (x : w64) : w64 :=
  let fr := logFraction x
  let ki := logExponent x
  if reduce fr then evaluate (bits (float64Mul fr (W64 0x4000000000000000))) (ki - W64 1)
  else evaluate fr ki

end Perennial.math
