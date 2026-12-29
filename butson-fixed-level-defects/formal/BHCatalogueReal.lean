module

import BHOcticPhase
public import BHCatalogueOctic

/-! The real test keeps the two Cartesian components separately, without
splitting a real coefficient into rational and irrational parts. -/

public section

noncomputable section
namespace BHCatalogue

open BHPrintedPair.P8 (positive atFirst)
open scoped ComplexConjugate

open BHOcticPhase (root_parts)

private theorem coefficient (z : ZMod 8) (t : Fin 4) :
    ((coeff true t z).1 : ℝ) + Real.sqrt 2 * (coeff true t z).2 =
      2 * (if t = 0 then (positive 8 ^ z.val).re
        else if t = 1 then (positive 8 ^ z.val).im else 0) := by
  have h3 : positive 8 ^ 3 = positive 8 * Complex.I := by
    rw [pow_succ, square, mul_comm]
  have h5 : positive 8 ^ 5 = -positive 8 := by rw [pow_succ, fourth, neg_one_mul]
  have h6 : positive 8 ^ 6 = -Complex.I := by
    rw [show 6 = 4 + 2 by rfl, pow_add, fourth, square, neg_one_mul]
  have h7 : positive 8 ^ 7 = -(positive 8 * Complex.I) := by
    rw [pow_succ, h6, neg_mul, mul_comm]
  change Fin 8 at z
  fin_cases t <;> fin_cases z <;>
    norm_num [coeff, ZMod.val, h3, fourth, h5, h6, h7, square,
      Complex.mul_re, Complex.mul_im, root_parts.1, root_parts.2] <;> ring

private theorem components (e : Board) (i k : I) (X : Matrix I I ℝ) (t : Fin 4) :
    let z := ∑ j, matrix e i j * conj (matrix e k j) *
      (Complex.ofRealHom (X i j) - Complex.ofRealHom (X k j))
    row true (Real.sqrt 2) e i k t X =
      2 * (if t = 0 then z.re else if t = 1 then z.im else 0) := by
  simp only [row, coefficient, ratio]
  by_cases h0 : t = 0
  · simp only [ite_eq_left h0, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re]
    ring
  · by_cases h1 : t = 1
    · simp only [ite_eq_right h0, ite_eq_left h1, Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.mul_im]
      ring
    · simp [h0, h1]

/-- The two active real rows of each split pair are twice the real and
imaginary parts of the actual dephased phase equation. -/
theorem system_real (e : Board) :
    system true (Real.sqrt 2) e = atFirst Complex.ofRealHom (matrix e) 0 := by
  apply system_of_ordered
  · intro x
    exact Complex.conj_ofReal x
  · intro X i k
    constructor
    · intro zero t
      rw [components, zero]
      simp
    · intro rows
      have re := rows 0
      have im := rows 1
      rw [components] at re im
      apply Complex.ext
      · simpa using re
      · simpa using im

end BHCatalogue
end
