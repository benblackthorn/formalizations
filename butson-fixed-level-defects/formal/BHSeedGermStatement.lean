module

public import BHRamificationStatement

public section
noncomputable section

namespace BHRamification

open BHWholeGerm (Whole)

/-- Values before cancellation, in the labelling of the two adjacent blocks.
The three real norms use the supplied order for the roots of each cubic. -/
@[expose] def seedValues : Prop :=
  ‖(corner z0).det‖ ^ 2 = 4 ∧
  ‖(side z0 x0).det‖ ^ 2 = 8 ∧
  ‖(side (tr z0) p0).det‖ ^ 2 = 8 ∧
  delta z0 = 2 + 2 * (Real.sqrt 2 : ℂ) ∧ delta (tr z0) = 2 ∧
  c6 z0 = 16 * (1 - Complex.I) * (2 - (Real.sqrt 2 : ℂ)) ∧
  c6 (tr z0) = 16 * (1 - Complex.I) * (Real.sqrt 2 : ℂ) ∧
  (∀ j, ‖den z0 (x0 j)‖ ^ 2 =
    ![48 + 32 * Real.sqrt 2,48 + 32 * Real.sqrt 2,272 + 192 * Real.sqrt 2] j) ∧
  (∀ j, ‖den (tr z0) (p0 j)‖ ^ 2 =
    ![48 + 32 * Real.sqrt 2,48 - 32 * Real.sqrt 2,16] j) ∧
  U z0 = -((Real.sqrt 2 : ℂ) * (1 + Complex.I)) ∧ U (tr z0) = -U z0 ∧
  V z0 = Complex.I ∧ V (tr z0) = Complex.I

/-- The exact seed data and discriminant velocity hold unconditionally.
The chart for all nearby labelled solutions uses the cited reconstruction implication. -/
@[expose] def germClaim : Prop :=
  seedTests ∧ seedValues ∧ derivativeTest ∧
  HasDerivAt (fun θ : ℝ => omega ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))])
    (34 + 24 * (Real.sqrt 2 : ℂ)) 0 ∧
  (Reconstruction → ∃ F R, Whole F R)

end BHRamification
end
