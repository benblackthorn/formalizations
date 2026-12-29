module

public import BHKarlssonCell


public section

noncomputable section

namespace BHKarlsson

open BHT11Amplify (hadamard)
open scoped ComplexConjugate Matrix

/-- The Gram condition on a two-by-two block. -/
@[expose] def Gram (A : Small) := A * Aᴴ = (2 : ℂ) • (1 : Small)

theorem top_gram {x : ℂ} (hx : Phase x) : Gram (top x) := by
  unfold Phase at hx
  unfold Gram
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [top, hx] <;> ring

theorem side_gram {y : ℂ} (hy : Phase y) : Gram (side y) := by
  unfold Phase at hy
  unfold Gram
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [side, hy] <;> ring

theorem core_gram {a b : ℂ} (bal : Balanced a b) : Gram (core a b) := by
  unfold Balanced at bal
  unfold Gram
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [core] <;>
    first | exact bal | ring1 | convert bal using 1; ring

theorem cell_cross (A B : Small) {x : ℂ} (hx : Phase x) (y z : ℂ) :
    cell A x y * (cell B x z)ᴴ = (1 / 2 : ℂ) • (side y * (A * Bᴴ) * (side z)ᴴ) := by
  have e : side y * A * top x * (side z * B * top x)ᴴ =
      side y * A * (top x * (top x)ᴴ) * Bᴴ * (side z)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h : top x * (top x)ᴴ = (2 : ℂ) • (1 : Small) := top_gram hx
  simp only [cell, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [e, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
  norm_num [smul_smul, Matrix.mul_assoc]

theorem cell_gram {A : Small} (ha : Gram A) {x y : ℂ} (hx : Phase x) (hy : Phase y) :
    Gram (cell A x y) := by
  have hs : side y * (side y)ᴴ = (2 : ℂ) • (1 : Small) := side_gram hy
  unfold Gram at ha ⊢
  rw [cell_cross _ _ hx, ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hs]
  norm_num [smul_smul]

theorem cell_top (A : Small) {x : ℂ} (hx : Phase x) (y : ℂ) :
    cell A x y * (top x)ᴴ = side y * A := by
  have h : top x * (top x)ᴴ = (2 : ℂ) • (1 : Small) := top_gram hx
  rw [cell, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]
  norm_num [smul_smul]

theorem recover_core (A : Small) {x y : ℂ} (hx : Phase x) (hy : Phase y) :
    (1 / 2 : ℂ) • ((side y)ᴴ * cell A x y * (top x)ᴴ) = A := by
  have h : (side y)ᴴ * side y = (2 : ℂ) • (1 : Small) := by
    unfold Phase at hy
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [side, mul_comm (conj y) y, hy] <;> ring
  rw [Matrix.mul_assoc, cell_top _ hx, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul]
  norm_num [smul_smul]

theorem gram_hadamard {A : Small} (ha : Gram A) (h : ∀ i j, Phase (A i j)) :
    hadamard A := by
  have e (i j : Fin 2) :
      (∑ k, A i k * conj (A j k)) = (2 : ℂ) * (1 : Small) i j :=
    congrArg (fun B : Small => B i j) ha
  refine ⟨h, fun i => ?_, fun i j ne => ?_⟩
  · simp [e]
  · simp [e, ne]

theorem top_flat {x : ℂ} (h : Phase x) (i j : Fin 2) : Phase (top x i j) := by
  fin_cases i <;> fin_cases j <;> first | exact h | exact h.neg | simp [Phase, top]

theorem side_flat {y : ℂ} (h : Phase y) (i j : Fin 2) : Phase (side y i j) := by
  fin_cases i <;> fin_cases j <;> first | exact h | exact h.neg | simp [Phase, side]

end BHKarlsson
end
