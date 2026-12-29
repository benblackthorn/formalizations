module

public import Cyc22DigitsLabelChart
import Mathlib.Algebra.Polynomial.Eval.Defs

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Reduction of coefficients from modulus 1331 to eleven. -/
@[expose] def down : ZMod 1331 →+* ZMod 11 :=
  ZMod.castHom (by decide : 11 ∣ 1331) (ZMod 11)

theorem root_mod : Phi.eval₂ down 1 = 0 := by
  rw [← Polynomial.eval_map,Phi,Polynomial.map_cyclotomic,
    Polynomial.cyclotomic_prime,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow,Polynomial.eval_X,one_pow,Finset.sum_const,
    Finset.card_range,Nat.smul_one_eq_cast,ZMod.natCast_self]

/-- Specialize the actual chart at W=1 in characteristic eleven.
This is not the test for a zero last entry. -/
@[expose] def reduce : Chart →+* ZMod 11 := AdjoinRoot.lift down 1 root_mod

theorem reduce_W : reduce W = 1 := AdjoinRoot.lift_root root_mod

end C22Digits

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
