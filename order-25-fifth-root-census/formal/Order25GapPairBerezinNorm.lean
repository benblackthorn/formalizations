module

public import Order25GapPairCharpoly
import Mathlib.Data.Fintype.BigOperators

/-! For the two ordered block maps, prove LᴴL = RᴴR = 25I and compute the entries of LᴴR. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm

open scoped ComplexConjugate
open Matrix
open LegendrePairs.Order25.Lines (Gram)

/-- An entry of the original matrix, viewed as a coordinate of the angular operator. -/
abbrev Slot := LegendrePairs.Order25.FifthCensus.GapPair.Spectral.Grid

/-- Ordered output (i,j), input (x,y). First-row index is retained. -/
@[expose] def leftMatrix (H : Square) : Matrix Slot Slot ℂ :=
  Matrix.of fun (i,j) (x,y) =>
    if i = x then H i y * conj (H j y) else 0

/-- Ordered output (i,j), input (x,y). Second-row index is retained. -/
@[expose] def rightMatrix (H : Square) : Matrix Slot Slot ℂ :=
  Matrix.of fun (i,j) (x,y) =>
    if j = x then H i y * conj (H j y) else 0

private theorem column_gram (H : Square) (h : Gram H) :
    ∀ y t : Axis, (∑ j, H j y * conj (H j t)) = if y=t then 25 else 0 := by
  classical
  let M : Matrix Axis Axis ℂ := Matrix.of H
  have hs : M * Mᴴ = (25 : ℂ) • (1 : Matrix Axis Axis ℂ) := by
    ext i j
    simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h i j
  have hu : M * ((25 : ℂ)⁻¹ • Mᴴ) = 1 := by
    rw [Matrix.mul_smul, hs, smul_smul]
    norm_num
  have hl : ((25 : ℂ)⁻¹ • Mᴴ) * M = 1 := mul_eq_one_comm.mp hu
  have hm : Mᴴ * M = (25 : ℂ) • (1 : Matrix Axis Axis ℂ) := by
    calc
      Mᴴ * M = (25 : ℂ) • (((25 : ℂ)⁻¹ • Mᴴ) * M) := by
        rw [Matrix.smul_mul, smul_smul]
        norm_num
      _ = _ := by rw [hl]
  intro y t
  have e := congrFun (congrFun hm t) y
  simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    mul_comm, eq_comm] using e

theorem left_adjoint_mul (H : Square) (h : Gram H)
    (flat : ∀ i y, H i y * conj (H i y) = 1) :
    (leftMatrix H)ᴴ * leftMatrix H = (25 : ℂ) • (1 : Matrix Slot Slot ℂ) := by
  classical
  ext ⟨i,y⟩ ⟨l,t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hil : i = l
  · subst l
    rw [Finset.sum_eq_single i]
    · calc
        _ = (conj (H i y) * H i t) * (∑ j, H j y * conj (H j t)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_apply, leftMatrix, Matrix.of_apply,
            ite_true, Complex.star_def, map_mul, starRingEnd_self_apply]
          ring
        _ = _ := by
          rw [column_gram H h]
          by_cases hyt : y = t
          · subst t
            simp [mul_comm (conj (H i y)) (H i y), flat]
          · simp [hyt]
    · intro x _ hx
      simp [Matrix.conjTranspose_apply, leftMatrix, hx]
    · simp
  · have zero (x j : Axis) :
        ((leftMatrix H)ᴴ) (i,y) (x,j) * leftMatrix H (x,j) (l,t) = 0 := by
      by_cases hxi : x = i
      · subst x
        simp [leftMatrix, hil]
      · simp [Matrix.conjTranspose_apply, leftMatrix, hxi]
    simp only [zero, Finset.sum_const_zero]
    simp [hil]

theorem right_adjoint_mul (H : Square) (h : Gram H)
    (flat : ∀ i y, H i y * conj (H i y) = 1) :
    (rightMatrix H)ᴴ * rightMatrix H = (25 : ℂ) • (1 : Matrix Slot Slot ℂ) := by
  classical
  ext ⟨i,y⟩ ⟨l,t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  by_cases hil : i = l
  · subst l
    rw [Finset.sum_eq_single i]
    · calc
        _ = (H i y * conj (H i t)) * (∑ j, H j t * conj (H j y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_apply, rightMatrix, Matrix.of_apply,
            ite_true, Complex.star_def, map_mul, starRingEnd_self_apply]
          ring
        _ = _ := by
          rw [column_gram H h]
          by_cases hyt : y = t
          · subst t
            simp [flat]
          · simp [hyt, Ne.symm hyt]
    · intro x _ hx
      simp [Matrix.conjTranspose_apply, rightMatrix, hx]
    · simp
  · have zero (x j : Axis) :
        ((rightMatrix H)ᴴ) (i,y) (j,x) * rightMatrix H (j,x) (l,t) = 0 := by
      by_cases hxi : x = i
      · subst x
        simp [rightMatrix, hil]
      · simp [Matrix.conjTranspose_apply, rightMatrix, hxi]
    simp only [zero, Finset.sum_const_zero]
    simp [hil]

/-- There is exactly one term: original ordered output (i,j). -/
theorem cross_entry (H : Square) (i y j t : Axis) :
    ((leftMatrix H)ᴴ * rightMatrix H) (i,y) (j,t) =
      conj (H i y) * H j y * H i t * conj (H j t) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (i,j)]
  · simp only [Matrix.conjTranspose_apply, leftMatrix, rightMatrix,
      Matrix.of_apply, ite_true, Complex.star_def, map_mul, starRingEnd_self_apply]
    ring
  · intro z _ hz
    rcases z with ⟨r,s⟩
    by_cases hri : r = i
    · subst r
      have hsj : s ≠ j := fun e => hz (by rw [e])
      simp [rightMatrix, hsj]
    · simp [Matrix.conjTranspose_apply, leftMatrix, hri]
  · simp

end LegendrePairs.Order25.FifthCensus.GapPair.BerezinNorm
end
