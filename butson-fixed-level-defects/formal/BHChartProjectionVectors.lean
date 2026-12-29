module

public import BHChartProjectionStatement

import BHChartProjectionWeights

public section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base atFirst)

/-- Four real tangent vectors in the basis 1, √2, with their common denominator
    four cleared. The first index specifies the coefficient of √2 when true. -/
@[expose] def data (b : Bool) (g : Fin 4) (i j : Fin 6) : ℤ :=
  if b then
    ![![![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, -2, 0],
        ![0, -2, -2, -2, -2, -2],
        ![0, 2, 0, 0, 0, 0],
        ![0, 0, 0, -2, 0, 0]],
      ![![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 1, 0, 1, 1],
        ![0, 1, 0, 1, 1, 0],
        ![0, -1, -1, -2, -2, -1],
        ![0, 0, -1, -1, -2, -1]],
      ![![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, -2, 0, 0, -2],
        ![0, 0, 2, 2, 2, 2],
        ![0, 0, 2, 2, 2, 2],
        ![0, 0, 2, 4, 4, 2]]] g i j
  else
    ![![![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 4, 4, 0],
        ![0, 0, 4, 4, 4, 4],
        ![0, 0, 4, 4, 4, 4],
        ![0, 0, 0, 4, 4, 0]],
      ![![0, 0, 0, 0, 0, 0],
        ![0, 0, 4, 0, 0, 4],
        ![0, 0, 2, 0, 0, 2],
        ![0, 0, 2, 0, 0, 2],
        ![0, 0, 2, 0, 0, 2],
        ![0, 0, 2, 0, 0, 2]],
      ![![0, 0, 0, 0, 0, 0],
        ![0, 4, 0, 4, 0, 0],
        ![0, 2, 1, 0, -2, -1],
        ![0, 2, -1, 0, -2, -3],
        ![0, 2, -3, 0, -2, -1],
        ![0, 2, -1, 0, -2, 1]],
      ![![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, -4, 4, 0],
        ![0, 0, 0, 0, 4, 0],
        ![0, 0, 0, 0, 4, 4],
        ![0, 0, 4, 0, 4, 0],
        ![0, 0, 0, 0, 4, 0]]] g i j

private def difference (b : Bool) (g : Fin 4) (i k j : Fin 6) : ℤ :=
  data b g i j - data b g k j

/- Both integer components of every split row vanish separately. -/
private theorem test : ∀ g : Fin 4, ∀ i k : Fin 6, i < k → ∀ s : Bool,
    (∑ j, (weight false i k j s * difference false g i k j +
      2 * weight true i k j s * difference true g i k j)) = 0 ∧
    (∑ j, (weight false i k j s * difference true g i k j +
      weight true i k j s * difference false g i k j)) = 0 := by
  decide +kernel

private theorem axes : ∀ b g, (∀ i, data b g i 0 = 0) ∧ (∀ j, data b g 0 j = 0) := by
  decide +kernel

theorem data_selected : ∀ b g j, data b g (selected j).1 (selected j).2 =
    if b then 0 else if j = g then 4 else 0 := by
  decide +kernel

/-- The four tangent vectors, normalized to take the value four at their own coordinate. -/
@[expose] def vector (g : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (data false g i j : ℝ) + Real.sqrt 2 * data true g i j

theorem vector_selected (g j : Fin 4) :
    vector g (selected j).1 (selected j).2 = if j = g then 4 else 0 := by
  simp [vector, data_selected]

private theorem vector_row (g : Fin 4) (i k : Fin 6) (lt : i < k) (s : Bool) :
    splitRow (vector g) i k s = 0 := by
  have expand (a b x y z w : ℝ) :
      (a + Real.sqrt 2 * b) * ((x + Real.sqrt 2*y) - (z + Real.sqrt 2*w)) =
      (a * (x-z) + 2*b*(y-w)) + Real.sqrt 2 * (a*(y-w) + b*(x-z)) := by
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have h := test g i k lt s
  have u := congrArg (fun x : ℤ => (x : ℝ)) h.1
  have v := congrArg (fun x : ℤ => (x : ℝ)) h.2
  simp only [difference, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, Int.cast_zero] at u v
  simp only [splitRow, vector, Matrix.of_apply, expand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, u, v, mul_zero, add_zero]

theorem vector_tangent (g : Fin 4) : vector g ∈ atFirst Complex.ofRealHom base 0 := by
  refine ⟨(rows_iff _).mpr (vector_row g), ?_, ?_⟩
  · intro i
    simp [vector, (axes false g).1, (axes true g).1]
  · intro j
    simp [vector, (axes false g).2, (axes true g).2]

end BHChartProjection
end
