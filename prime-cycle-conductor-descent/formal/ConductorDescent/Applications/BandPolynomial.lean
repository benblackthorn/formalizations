module

public import ConductorDescent.Applications.BandFrequency
import Mathlib.Algebra.Polynomial.Div

/-!
# The height polynomial at a time character

The lowest occupied level supplies the constant coefficient.
The highest gives the leading coefficient. The sum of all
coefficients vanishes at a nonprincipal character.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}

/-- Time character with exponents read upwards from the lower endpoint. -/
@[expose]
noncomputable def rowPoly (ω : K) (j : ZMod 29) (U : Heights) (a : ℤ) : K[X] :=
  ∑ i, C (χ ω (j * i.toAdd)) * X ^ (U i - a).toNat

/-- Opposite time character with exponents read downwards from the upper endpoint. -/
@[expose]
noncomputable def dualPoly (ω : K) (j : ZMod 29) (U : Heights) (a : ℤ) (w : ℕ) : K[X] :=
  rowPoly ω (-j) (-U) (-(a + w))

theorem Band.neg (h : Band U a w) : Band (-U) (-(a + w)) w := by
  obtain ⟨i, hi⟩ := h.low
  obtain ⟨k, hk⟩ := h.high
  refine ⟨h.pos, ?_, ⟨k, by rw [Pi.neg_apply, hk]⟩, ⟨i, by rw [Pi.neg_apply, hi]; omega⟩⟩
  intro t
  rw [Pi.neg_apply]
  have := h.limits t
  omega

theorem at_one (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) (U : Heights) (a : ℤ) :
    X - C (1 : K) ∣ rowPoly ω j U a := by
  apply dvd_iff_isRoot.mpr
  simp only [Polynomial.IsRoot, rowPoly, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, one_pow, mul_one, char_sum hω hj]

variable [CharP K 5]

theorem Band.coeff (h : Band U a w) (ω : K) (j : ZMod 29) (n : ℕ) :
    (rowPoly ω j U a).coeff n = hat ω j (level U (a + n)) := by
  rw [rowPoly, finsetSum_coeff, hat]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.limits i
  have he : n = (U i - a).toNat ↔ U i = a + n := by omega
  simp only [coeff_C_mul_X_pow, he, level, apply_ite, map_one, map_zero,
    ite_mul, one_mul, zero_mul]
  split <;> rfl

theorem Band.degree (h : Band U a w) (hc : RowCounts U)
    (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) :
    (rowPoly ω j U a).natDegree = w := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i _
    have := h.limits i
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  rw [h.coeff]
  exact spectrum hω hj hc h.high h.low (by have := h.pos; omega)

end ConductorDescent.HeightFactors
