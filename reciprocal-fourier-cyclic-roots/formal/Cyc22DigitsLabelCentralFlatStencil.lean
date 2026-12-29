module

public import Cyc22DigitsLabelCentralFlatVector
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Unit pulse at the indicated residue. -/
@[expose] def spot (a : F) : CoeffRow := fun i => if a = i then 1 else 0

/-- Signed sum of point masses at scaled and shifted sites. -/
@[expose] def drift (C : Keys) (x : F) : CoeffRow :=
  ∑ a ∈ C, (spot (a*x) - spot (1+a*(x-1)))

/-- Retain the uniform term on the two nonordinary sites;
it need not be zero as an integral coefficient vector. -/
@[expose] def stencil (C : Keys) (x : F) : CoeffRow :=
  drift Finset.univ x - (drift C x + drift C x)

/-- Difference of unit pulses at zero and one. -/
abbrev blankThreshold : CoeffRow := spot 0 - spot 1
/-- Doubled difference of unit pulses at zero and one. -/
abbrev secondThreshold : CoeffRow := blankThreshold + blankThreshold

variable {R : Type*} [CommRing R]

theorem pair_spot (g : F → R) (a : F) : pairWith g (spot a) = g a := by
  rw [pair_eval,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [spot]
  · intro i _ hi
    simp [spot,Ne.symm hi]

theorem pair_drift (g : F → R) (C : Keys) (x : F) :
    pairWith g (drift C x) = ∑ a ∈ C, (g (a*x) - g (1+a*(x-1))) := by
  simp only [drift,map_sum,map_sub,pair_spot]

theorem drift_value (C : Keys) (x i : F) :
    drift C x i = ∑ a ∈ C, (spot (a*x) i - spot (1+a*(x-1)) i) := by
  simp only [drift,Finset.sum_apply,Pi.sub_apply]

theorem drift_mass (C : Keys) (x : F) : massAt (drift C x) = 0 := by
  simp only [massAt,pair_drift,sub_self,Finset.sum_const_zero]

theorem stencil_mass (C : Keys) (x : F) : massAt (stencil C x) = 0 := by
  rw [stencil,map_sub,map_add,drift_mass,drift_mass,zero_add,sub_self]

theorem second_mass : massAt secondThreshold = 0 := by
  simp only [massAt,secondThreshold,blankThreshold,map_add,map_sub,pair_spot,sub_self,zero_add]

theorem second_price (q : C22ProjectiveRoot) (k : F) :
    priceAt q k secondThreshold = 2*(1-capWave q k) := by
  simp only [priceAt,secondThreshold,blankThreshold,map_add,map_sub,pair_spot,
    mul_zero,mul_one,capWave_zero,two_mul]

/-- Wave difference comparing a scaled site with its translated counterpart. -/
abbrev viewAt (q : C22ProjectiveRoot) (k x a : F) :=
  capWave q (k*(a*x)) - capWave q (k*(1+a*(x-1)))

theorem stencil_price (q : C22ProjectiveRoot) (k : F) (C : Keys) (x : F) :
    priceAt q k (stencil C x) =
      (∑ a : F, viewAt q k x a) - 2 * ∑ a ∈ C, viewAt q k x a := by
  rw [priceAt,stencil,map_sub,map_add,pair_drift,pair_drift,two_mul]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
