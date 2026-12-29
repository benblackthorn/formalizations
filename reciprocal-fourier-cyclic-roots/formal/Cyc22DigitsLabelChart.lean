module

public import Cyc22DigitsLabel
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)

/-- Eleventh cyclotomic polynomial over the integers modulo 1331. -/
abbrev Phi : Polynomial (ZMod 1331) := Polynomial.cyclotomic 11 (ZMod 1331)
/-- Algebra obtained by adjoining a root of the eleventh cyclotomic polynomial. -/
abbrev Chart := AdjoinRoot Phi
/-- Distinguished root in the cyclotomic coefficient algebra. -/
abbrev W : Chart := AdjoinRoot.root Phi

theorem modulus_chart : (11 : Chart)^3 = 0 := by
  have h := congrArg (AdjoinRoot.of Phi) (ZMod.natCast_self ((11 : ℕ)^3))
  rw [map_natCast,map_zero,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem root_over_int :
    Polynomial.aeval W (Polynomial.cyclotomic 11 ℤ) = 0 := by
  rw [W,AdjoinRoot.aeval_eq_of_algebra,Polynomial.map_cyclotomic]
  exact AdjoinRoot.mk_self

end C22Digits

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
