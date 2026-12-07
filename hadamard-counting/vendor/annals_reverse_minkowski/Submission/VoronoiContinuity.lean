/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified for the Hadamard counting supplement. Remove discreteness from `volume_tieSet_zero`.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.VoronoiMeasure

@[expose] public section

open Module Real MeasureTheory
open scoped Real BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Null volume of the Voronoi tie set

Let `ℒ` be a countable integer submodule. Each nonzero element of `ℒ` determines
a hyperplane of points equidistant from that element and zero. The tie set is
the union of these hyperplanes and has volume zero.
-/

namespace Submission.VoronoiContinuity

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "VC" => Submission.Voronoi.voronoi




/-- The set of points equidistant from zero and some nonzero element of the integer
submodule. Each such equality describes a bisecting hyperplane. -/
def tieSet (ℒ : Submodule ℤ E) : Set E :=
  {x | ∃ y : ℒ, y ≠ 0 ∧ inner ℝ x (y : E) = ‖(y : E)‖ ^ 2 / 2}



/-- The tie set of a countable integer submodule is a countable union of hyperplanes
of volume zero, so it has volume zero. -/
lemma volume_tieSet_zero {ℒ : Submodule ℤ E} [Countable ℒ] :
    volume (tieSet ℒ) = 0 := by
  classical
  have hS : tieSet ℒ = ⋃ y : {y : ℒ // y ≠ 0},
      {x : E | inner ℝ x (y.1 : E) = ‖(y.1 : E)‖ ^ 2 / 2} := by
    ext x
    simp [tieSet]
  rw [hS]
  rw [measure_iUnion_null]
  intro y
  have hz : volume {x : E | inner ℝ (x - (0 : E)) (y.1 : E) = ‖(y.1 : E)‖ ^ 2 / 2} = 0 :=
    Submission.VoronoiMeasure.hyperplane_measure_zero (p := (0 : E)) (h := (y.1 : E)) (by
      intro hz
      exact y.2 (Subtype.ext hz))
  simpa using hz





end Submission.VoronoiContinuity
