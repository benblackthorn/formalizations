module

public import ConductorDescent.Applications.BandCorners
import ConductorDescent.Applications.BandDivisor

/-!
# A proper common factor besides the root at one

The selected time frequency exhibits a divisor of intermediate
degree shared by the two rows. The dual polynomials do not
both retain that divisor.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}

/-- Common factor with an extra zero, counting multiplicity. -/
structure Factor (w : ℕ) (P Q R S D : K[X]) : Prop where
  lower : 2 ≤ D.natDegree
  strict : D.natDegree < w
  one : X - C 1 ∣ D
  first : D ∣ P
  second : D ∣ Q
  greatest : ∀ E, E ∣ P → E ∣ Q → E ∣ D
  lost : ¬(D ∣ R ∧ D ∣ S)

private theorem extract {P Q R S : K[X]} (h : Distinct w P Q R S)
    (hp : X - C 1 ∣ P) (hq : X - C 1 ∣ Q) (hr : X - C 1 ∣ R) (hs : X - C 1 ∣ S) :
    ∃ D, Factor w P Q R S D := by
  classical
  let := EuclideanDomain.gcdMonoid K[X]
  exact ⟨gcd P Q, h.lower 1 hp hq hr hs, h.strict, dvd_gcd hp hq,
    gcd_dvd_left _ _, gcd_dvd_right _ _, fun _ => dvd_gcd, h.unbalanced⟩

variable [CharP K 5]

theorem common_factor (hω : IsPrimitiveRoot ω 29)
    (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hi : (∃ i, a < U i ∧ U i < a + w) ∨ (∃ i, b < V i ∧ V i < b + w)) :
    ∃ j : ZMod 29, (j = 1 ∨ j = 2) ∧ ∃ D,
      Factor w (rowPoly ω j U a) (rowPoly ω j V b)
        (dualPoly ω j U a w) (dualPoly ω j V b w) D := by
  obtain ⟨j, hj, hd⟩ := selected hω h g hc hi
  have hn : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
  have ht := neg_ne_zero.mpr hn
  exact ⟨j, hj, extract hd (at_one hω hn _ _) (at_one hω hn _ _)
    (at_one hω ht _ _) (at_one hω ht _ _)⟩

end ConductorDescent.HeightFactors
