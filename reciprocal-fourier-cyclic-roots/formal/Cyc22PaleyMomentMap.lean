module

public import Cyc22PaleyStencil
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- Only integer coefficients are mapped into the residue field.
In particular this is not a homomorphism out of the complex numbers. -/
@[expose] def momentMap (k : ℕ) : Polynomial ℤ →+ F where
  toFun p := ∑ i : F, (p.coeff i.val : F) * i^k
  map_zero' := by simp
  map_add' p r := by
    simp only [Polynomial.coeff_add,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem moment_monomial (k : ℕ) (a : F) :
    momentMap k ((Polynomial.X : Polynomial ℤ)^a.val) = a^k := by
  change (∑ i : F, (((Polynomial.X : Polynomial ℤ)^a.val).coeff i.val : F) * i^k) = _
  rw [Finset.sum_eq_single a]
  · rw [Polynomial.coeff_X_pow_self,Int.cast_one,one_mul]
  · intro i _ hi
    rw [Polynomial.coeff_X_pow,ite_eq_right ((ZMod.val_injective 11).ne hi),Int.cast_zero,zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem moment_stencil {P N : Keys} {t u v : F} (hz : stencilPoly P N t u v = 0)
    (k : ℕ) : signSum P N (stencil (fun a => a^k) t u v) = 0 := by
  have he := congrArg (momentMap k) hz
  simpa only [stencilPoly,signSum,stencil,map_sub,map_add,map_sum,map_zero,
    moment_monomial] using he

/-- Spectrum words need not be balanced for this implication. -/
theorem eval_stencil (q : C22ProjectiveRoot) (P N : Keys) (t u v : F) :
    atValue (c22ActualCRTPrimeRoot q) (stencilPoly P N t u v) =
      signSum P N (stencil (capWave q) t u v) := by
  simp only [stencilPoly,signSum,stencil,map_sub,map_add,map_sum,map_pow,atValue_X,capWave]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
