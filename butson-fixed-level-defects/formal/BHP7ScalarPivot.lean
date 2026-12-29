module

public import BHP7OrderedPivot

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

/- Four lanes use this same B, ordered column complement and row map.
   A cached product T is accepted only with its defining equation. -/
namespace Butson.EightGap.Spin.Scaled

variable {K J E : Type} [Field K] [Fintype J] [DecidableEq J]
  [Fintype E] [DecidableEq E] {r d : ℕ}

private theorem selected {I L : Type} (B : Matrix I E K) (f : L → E) (i : I) (j : L) :
    (B * put (K := K) f) i j = B i (f j) := by
  rw [Matrix.mul_apply]
  simp only [put, Matrix.of_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

private theorem corner {I L : Type} (B : Matrix J E K) (ρ : I → J)
    (f : L → E) (i : I) (j : L) :
    (pick (K := K) ρ * B * put (K := K) f) i j = B (ρ i) (f j) := by
  rw [selected, Matrix.mul_apply]
  simp only [pick, Matrix.of_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

theorem scalar_pass (B : Matrix J E K) (e : (Fin r ⊕ Fin d) ≃ E) (ρ : Fin r → J)
    (N : Matrix (Fin r) (Fin r) K) (T : Matrix (Fin r) (Fin d) K)
    (m : K) (hm : m ≠ 0)
    (pivot : ∀ i j, (∑ k, N i k * B (ρ k) (piv e j)) = if i = j then m else 0)
    (middle : ∀ i j, (∑ k, N i k * B (ρ k) (free e j)) = T i j)
    (schur : ∀ x j, m * B x (free e j) = ∑ i, B x (piv e i) * T i j) :
    (ordered e ρ N m).Pass B := by
  have hT : N * (pick (K := K) ρ * B * put (K := K) (free e)) = T := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [corner]
    exact middle i j
  apply ordered_pass B e ρ N m hm
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp only [corner, mul_ite, mul_one, mul_zero]
    exact pivot i j
  · rw [hT]
    apply Matrix.ext
    intro x j
    rw [Matrix.smul_apply, smul_eq_mul, selected, Matrix.mul_apply]
    simp only [selected]
    exact schur x j

end Butson.EightGap.Spin.Scaled
