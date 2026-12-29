module

public import Order25LinesClasses
public import Order25FourIncidence
public import Mathlib.Data.Fintype.Perm
import Order25RowFactor
import Order25LinesRegular
import Mathlib.Data.Fintype.Pi

/-! Compute the size of the relabelling group and express the class count as a fixed-point
average. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

open Order25.RowIncidence.Geometry (Aff sizes)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

noncomputable instance configFinite : Fintype Config := by
  refine Fintype.ofSurjective (fun p : Profile × Raw => point ⟨p.1,p.2⟩) ?_
  intro x
  obtain ⟨⟨π,D⟩,rfl⟩ := point_onto x
  exact ⟨(π,D),rfl⟩

noncomputable instance classesFinite : Fintype Classes :=
  Fintype.ofSurjective q onto

theorem gamma_size : Fintype.card Gamma = 2400 := by
  change Fintype.card ((Equiv.Perm F) × Aff) = 2400
  rw [Fintype.card_prod,sizes.1,sizes.2.1]

/-- This identity is on Config and on the quotient of the original
    complex physical deck. No per-actor fixed count is a hypothesis. -/
theorem actual_average :
    (∑ g : Gamma, FourByFour.fixed act g) = 2400 * Fintype.card Classes := by
  have h := FourByFour.fibre_average act q onto same right
  rw [gamma_size] at h
  exact h

end LegendrePairs.Order25.Lines.Orbit
