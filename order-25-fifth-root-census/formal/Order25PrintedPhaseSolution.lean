module

import Order25PrintedFixedFibreSolution

public import Order25PrintedPhaseStatement
public import Order25PrintedProfilePhaseDimension
import Order25Profile00001Ordinary
import Order25ProfileRawFibre
import Mathlib.LinearAlgebra.Isomorphisms

/-! Compute the ten phase quotient dimensions and rule out dimension seven for profile 00001.
-/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open Order25.RowIncidence.Geometry (Q read)
open Order25.RowIncidence.Geometry.CountAct.Physical (phase phase_kernel phase_onto)
open LegendrePairs.Order25.Lines.Orbit (palette)
open GapPair.Projected.FourierRigidity (printedProfile)
open GapPair.Projected.FourierRigidity.Roster
  (expectedPhaseDim printed_phase_dimension read_printed_palette)

private def physicalLinear (L : Order25.RowIncidence.Geometry.Labels) :
    (PhysicalPhaseBoard ⧸ physicalFourStrips (read L)) ≃ₗ[F] Q (read L) := by
  rw [printed_strips_ker]
  exact LinearMap.quotKerEquivOfSurjective (phase L) (phase_onto L)

/-- Linear comparison on the physical phase quotient for a printed profile. -/
def printedPhaseLinear (i : Fin 10) :
    (PhysicalPhaseBoard ⧸ physicalFourStrips (printedProfile i)) ≃ₗ[F]
      Q (printedProfile i) := by
  have h := physicalLinear (palette (printedProfile i))
  rw [read_printed_palette i] at h
  exact h

/-- The full four-strip quotient for the ten rows of the profile table. -/
theorem printed_phase_dimension_physical (i : Fin 10) :
    Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (printedProfile i)) =
      expectedPhaseDim i :=
  (printedPhaseLinear i).finrank_eq.trans (printed_phase_dimension i)

private theorem expectedPhaseDim_read : ∀ i : Fin 10,
    expectedPhaseDim i = (![9,8,7,7,7,7,7,7,7,7] : Fin 10 → ℕ) i := by decide

theorem printedPhaseDimensions : printedPhaseClaim := by
  intro i
  exact (printed_phase_dimension_physical i).trans (expectedPhaseDim_read i)

theorem printedPhaseDimensions_literal :
    Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (printedProfile 0)) = 9 ∧
    Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (printedProfile 1)) = 8 :=
  ⟨printedPhaseDimensions (0 : Fin 10),printed_phase_dimension_physical (1 : Fin 10)⟩

/-- Treating the original single-exception word 00001 as a generic
nonconstant profile would drop a genuine quotient dimension. -/
theorem phase_dimension_drop_refuted :
    ¬ (∀ i : Fin 10,
      Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (printedProfile i)) =
        (![9,7,7,7,7,7,7,7,7,7] : Fin 10 → ℕ) i) := by
  intro bad
  have e : (8 : ℕ) = 7 :=
    (printed_phase_dimension_physical (1 : Fin 10)).symm.trans (bad 1)
  exact (by decide : (8 : ℕ) ≠ 7) e

end LegendrePairs.Order25.FifthCensus.ProfileData
end
