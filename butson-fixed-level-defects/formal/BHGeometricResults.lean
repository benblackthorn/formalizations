module

public import BHMinimalityStatement
public import BHChartProjectionOpeningStatement
public import BHRowChartStatement
public import BHSeedGermStatement

/-! Printed assertions on the order-six example. The two classification
inputs and the reconstruction implication are kept separate from all
unconditional calculations. -/

public section

noncomputable section
namespace BHGeometry

open BHMinimality
open BHKarlsson (Point Seed Chart)
open BHT11Amplify (hadamard)
open BHRowChart (Immersion Intersection Speeds)
open BHRamification (seedTests seedValues derivativeTest Reconstruction omega z0)
open BHWholeGerm (Whole)

/-- Equalities in smaller examples, the forbidden levels and the exact witness. -/
@[expose] def level : Prop :=
  fourRows ∧ (∀ c : ℂ, c * star c = 1 → EqualRanks (family c)) ∧
  primeFourier ∧ primeLength ∧ smallLevels ∧ witness ∧ leastLevel

/-- The conclusion using the two cited classification theorems. -/
@[expose] def order : Prop :=
  craigen → haagerup → leastOrder

/-- Both displayed integer ranks, the selected coordinates and the straight line. -/
@[expose] def tangent : Prop :=
  BHChartProjection.opening ∧ BHChartProjection.claim ∧ BHStraight.claim

/-- A basis from two charts and one choice of chart working for every outer matrix. -/
@[expose] def families : Prop :=
  BHKarlsson.claim ∧ ∃ F : Point → Seed, Chart false F ∧
    ∀ {J : Type} [Fintype J] [Nonempty J] (K : Matrix J J ℂ), hadamard K →
      Immersion K F ∧ Intersection K ∧ Speeds K F

/-- All nondegeneracy tests and the displayed transverse derivative at the chosen seed. -/
@[expose] def tests : Prop :=
  seedTests ∧ seedValues ∧ derivativeTest ∧
  HasDerivAt (fun θ : ℝ => omega ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))])
    (34 + 24 * (Real.sqrt 2 : ℂ)) 0

/-- The exhaustion of the nearby labelled solutions uses the stated reconstruction input. -/
@[expose] def localModel : Prop :=
  Reconstruction → ∃ F R, Whole F R

end BHGeometry
end
