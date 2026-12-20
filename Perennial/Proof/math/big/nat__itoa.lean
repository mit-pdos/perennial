/-
The proof of `math/big.nat.itoa`.
-/
module

public import Perennial.Spec.math.big.nat__itoa
public import Perennial.Proof.math.big.FormatMagnitude

public import Perennial.Spec.math.big.nat__div
public import Perennial.Spec.math.big.nat__expNN
public import Perennial.Spec.math.big.nat__sqr
public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Spec.math.big.mulAddVWW
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.nat.itoa.wp_proof
    (log : math.Log2.spec (GF := GF) (hG := hG))
    (get : math.big.getStack.spec (GF := GF) (hG := hG))
    (free : math.big.stack.free.spec (GF := GF) (hG := hG))
    (set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (maxpow : math.big.maxPow.spec (GF := GF) (hG := hG))
    (bitlen : math.big.nat.bitLen.spec (GF := GF) (hG := hG))
    (div : math.big.nat.divW.spec (GF := GF) (hG := hG))
    (cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (bigDiv : math.big.nat.div.spec (GF := GF) (hG := hG))
    (power : math.big.nat.expNN.spec (GF := GF) (hG := hG))
    (square : math.big.nat.sqr.spec (GF := GF) (hG := hG))
    (setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (mulAdd : math.big.mulAddVWW.spec (GF := GF) (hG := hG))
    (lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (tz : math.bits.TrailingZeros.spec (GF := GF) (hG := hG)) :
    math.big.nat.itoa.spec (GF := GF) (hG := hG) := fun m base domain => by
  rcases domain with ⟨packed, size⟩ | ⟨_, small⟩
  · exact math.big.wp_itoaAt (recursive := true) base (by simp) (math.big.wp_packedLog log size packed.bounds.2)
      get free set maxpow (fun ne => absurd packed.bounds.2 ne) bitlen tz
  rcases small with small | ⟨ne, size⟩
  · exact math.big.wp_smallRadix base (by
      rw [math.big.radix, ← _root_.Int.pow_mul]; omega) log get free set maxpow bitlen tz div cmp
  have exp : math.big.magnitudePower (GF := GF) (hG := hG) 1 :=
    fun p sn s x y m ws xs ys ms dx dy dm slow nx ny nm _ =>
      power p sn s x y m ws xs ys ms dx dy dm slow nx ny nm ⟨trivial, trivial, by simp⟩
  refine math.big.wp_itoaAt (recursive := true) base (by simp) ?_ get free set maxpow
    (fun _ => ⟨math.big.wp_divisors base (fun eq => absurd eq ne) exp square setWord set bitlen
      mulAdd lock unlock, math.big.wp_convertWords div bitlen cmp (fun _ => bigDiv)⟩) bitlen tz
  intro n lo hi _ bits
  iintro %Φ #Hpkg HΦ
  wp_apply log as %y %h
  iapply HΦ; ipureintro
  exact math.big.radix_room (by word) (by word) h size bits

end proof

end Perennial
