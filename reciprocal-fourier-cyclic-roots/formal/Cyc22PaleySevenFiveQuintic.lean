module

public import Cyc22PaleySevenFivePairs
public import Cyc22PaleySevenFiveDifferences

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- The real cyclotomic polynomial is used as an annihilator,
not an assumption about this choice of the order-eleven character. -/
theorem root_at (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    quintic (evenWave q g 1) = 0 := by
  have h : (∑ r : F, chi q g r) = 0 := by
    rw [← capWave_sum q hg]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [chi,mul_comm]
  have sites : (Finset.univ : Keys) = {0,1,-1,2,-2,3,-3,4,-4,5,-5} := by decide
  have a0 : (0:F) ∉ ({1,-1,2,-2,3,-3,4,-4,5,-5} : Keys) := by decide
  have a1 : (1:F) ∉ ({-1,2,-2,3,-3,4,-4,5,-5} : Keys) := by decide
  have a2 : (-1:F) ∉ ({2,-2,3,-3,4,-4,5,-5} : Keys) := by decide
  have a3 : (2:F) ∉ ({-2,3,-3,4,-4,5,-5} : Keys) := by decide
  have a4 : (-2:F) ∉ ({3,-3,4,-4,5,-5} : Keys) := by decide
  have a5 : (3:F) ∉ ({-3,4,-4,5,-5} : Keys) := by decide
  have a6 : (-3:F) ∉ ({4,-4,5,-5} : Keys) := by decide
  have a7 : (4:F) ∉ ({-4,5,-5} : Keys) := by decide
  have a8 : (-4:F) ∉ ({5,-5} : Keys) := by decide
  have a9 : (5:F) ∉ ({-5} : Keys) := by decide
  rw [sites,Finset.sum_insert a0,Finset.sum_insert a1,
    Finset.sum_insert a2,Finset.sum_insert a3,
    Finset.sum_insert a4,Finset.sum_insert a5,
    Finset.sum_insert a6,Finset.sum_insert a7,
    Finset.sum_insert a8,Finset.sum_insert a9,
    Finset.sum_singleton,chi_zero] at h
  have e : 1 + evenWave q g 1 + evenWave q g 2 + evenWave q g 3 +
      evenWave q g 4 + evenWave q g 5 = 0 := by
    unfold evenWave
    linear_combination h
  rw [even2_eval,even3_eval,even4_eval,even5_eval] at e
  unfold quintic
  linear_combination e

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
