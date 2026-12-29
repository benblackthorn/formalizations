module

public import BHGeometricResults

import BHMinimalitySolution
import BHRowChart
import BHChartProjectionSolution
import BHStraightSolution
import BHKarlssonSolution
import BHSeedGermSolution

public section

namespace BHGeometry

open BHMinimality
open BHKarlsson (Point Seed Chart)
open BHT11Amplify (hadamard)
open BHRowChart (Immersion Intersection Speeds)
open BHRamification (seedTests seedValues derivativeTest Reconstruction omega z0)
open BHWholeGerm (Whole)

/-- The level computation uses no classification premise. -/
theorem level_verified :
    fourRows ∧ (∀ c : ℂ, c * star c = 1 → EqualRanks (family c)) ∧
    primeFourier ∧ primeLength ∧ smallLevels ∧ witness ∧ leastLevel := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := BHMinimality.answer
  exact ⟨a,b,c,d,e,f,g⟩

/-- Apply the low-order classifications only in the order comparison. -/
theorem order_verified :
    craigen → haagerup → leastOrder := by
  obtain ⟨_,_,_,_,_,_,_,last⟩ := BHMinimality.answer
  exact last

/-- The rank check and both tangent descriptions agree at one seed. -/
theorem tangent_verified :
    BHChartProjection.opening ∧ BHChartProjection.claim ∧ BHStraight.claim :=
  ⟨BHChartProjection.opening_answer, BHChartProjection.answer, BHStraight.answer⟩

/-- The first of the two analytic charts extends independently over the outer rows. -/
theorem families_verified :
    BHKarlsson.claim ∧ ∃ F : Point → Seed, Chart false F ∧
      ∀ {J : Type} [Fintype J] [Nonempty J] (K : Matrix J J ℂ), hadamard K →
        Immersion K F ∧ Intersection K ∧ Speeds K F :=
  ⟨BHKarlsson.answer, BHRowChart.of_seed_results BHKarlsson.answer BHStraight.answer⟩

/-- The numerical tests precede the use of the reconstruction theorem. -/
theorem tests_verified :
    seedTests ∧ seedValues ∧ derivativeTest ∧
    HasDerivAt (fun θ : ℝ => omega ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))])
      (34 + 24 * (Real.sqrt 2 : ℂ)) 0 := by
  obtain ⟨a,b,c,d,_⟩ := BHRamification.germ_answer
  exact ⟨a,b,c,d⟩

/-- Recover the whole germ under precisely the cited reconstruction implication. -/
theorem local_model_verified :
    Reconstruction → ∃ F R, Whole F R :=
  BHRamification.germ_answer.2.2.2.2

end BHGeometry
