module

public import Cyc22ZeroRepeatCorrectionOrder
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin

public import Mathlib.LinearAlgebra.Matrix.Defs

set_option autoImplicit false

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

/-- Correction product shifted by the specified power of the base polynomial. -/
@[expose] noncomputable def shiftedCorrection {R : Type*} [CommRing R]
    (S : R[X]) (shift : ℕ) : R[X] :=
  S^shift * (-(∏ k ∈ Finset.range 10, (1-S^(k+1))))

/-- Exact composition of the actual integral denominator-clearing correction. -/
theorem integral_correction_comp (S : ℤ[X]) (shift : ℕ) :
    (X^shift * elevenCorrection).comp S = shiftedCorrection S shift := by
  change Polynomial.compRingHom S (X^shift * elevenCorrection) = _
  simp only [shiftedCorrection,elevenCorrection,map_mul,map_pow,map_neg,map_prod,map_sub,map_one,
    Polynomial.coe_compRingHom_apply,Polynomial.X_comp]

theorem shifted_correction_order {R : Type*} [CommRing R]
    (S : R[X]) (hS : S.eval 0 = 1) (shift : ℕ) :
    (X : R[X])^10 ∣ shiftedCorrection S shift := by
  have each (k : ℕ) : X ∣ (1-S^(k+1) : R[X]) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    simp [hS]
  have h := Finset.prod_dvd_prod_of_dvd (s := Finset.range 10)
    (fun _ => (X : R[X])) (fun k => 1-S^(k+1)) (fun k _ => each k)
  have h' : (X : R[X])^10 ∣ ∏ k ∈ Finset.range 10, (1-S^(k+1)) := by simpa using h
  obtain ⟨A,e⟩ := h'
  refine ⟨S^shift*(-A),?_⟩
  simp only [shiftedCorrection,e,mul_neg]; ring

section MatrixCorrection
variable {R K : Type*} [CommRing R] [DecidableEq K]

/-- Replace the particular tagged minority column; an equal residue in an H
column does not move that other column or change its tag. -/
@[expose] noncomputable def oneCorrectionColumn (M : Matrix (Fin 5) (Fin 5) R)
    (Z : Fin 5 → K) (y : K) (j : Fin 5) (g : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i k => if k = j then (if Z i = y then g else 0) else M i k

theorem one_correction_absent (M : Matrix (Fin 5) (Fin 5) R)
    (Z : Fin 5 → K) (y : K) (j : Fin 5) (g : R) (absent : ∀ i, Z i ≠ y) :
    (oneCorrectionColumn M Z y j g).det = 0 := by
  rw [Matrix.det_succ_column _ j]
  exact Finset.sum_eq_zero (fun i _ => by simp [oneCorrectionColumn,absent])

/-- Exact signed one-diagonal cofactor on its original physical row and column
after only this replacement. The other four columns are unchanged. -/
theorem one_correction_hit (M : Matrix (Fin 5) (Fin 5) R)
    (Z : Fin 5 → K) (hZ : Function.Injective Z) (y : K) (i j : Fin 5) (g : R)
    (hit : Z i = y) :
    (oneCorrectionColumn M Z y j g).det =
      (-1)^(i.val+j.val) * g * (M.submatrix i.succAbove j.succAbove).det := by
  rw [Matrix.det_succ_column _ j,Finset.sum_eq_single i]
  · have same :
        (oneCorrectionColumn M Z y j g).submatrix i.succAbove j.succAbove =
          M.submatrix i.succAbove j.succAbove := by
      ext r c
      simp [oneCorrectionColumn,Matrix.submatrix_apply,Fin.succAbove_ne]
    rw [same]
    simp [oneCorrectionColumn,hit]
  · intro r _ ne
    have absent : Z r ≠ y := fun h => ne (hZ (h.trans hit.symm))
    simp [oneCorrectionColumn,absent]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

/-- Both last slots are the tagged minorities, in the original order.
Their coefficient is the same shifted correction because both columns
were cleared with the same power. -/
@[expose] noncomputable def twoCorrectionColumns (M : Matrix (Fin 5) (Fin 5) R)
    (Z : Fin 5 → K) (y0 y1 : K) (g : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j =>
    if j = 3 then (if Z i = y0 then g else 0)
    else if j = 4 then (if Z i = y1 then g else 0)
    else M i j

theorem two_correction_factor (M : Matrix (Fin 5) (Fin 5) R)
    (Z : Fin 5 → K) (y0 y1 : K) (g : R) :
    (twoCorrectionColumns M Z y0 y1 g).det =
      g^2 * (twoCorrectionColumns M Z y0 y1 1).det := by
  let d : Fin 5 → R := fun j => if j=3 ∨ j=4 then g else 1
  have h : twoCorrectionColumns M Z y0 y1 g =
      twoCorrectionColumns M Z y0 y1 1 * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases h3 : j = 3
    · by_cases hi : Z i = y0 <;> simp [twoCorrectionColumns,d,h3,hi]
    · by_cases h4 : j = 4
      · by_cases hi : Z i = y1 <;> simp [twoCorrectionColumns,d,h4,hi]
      · simp [twoCorrectionColumns,d,h3,h4]
  rw [h,Matrix.det_mul,Matrix.det_diagonal]
  have prod : (∏ j, d j) = g^2 := by
    norm_num [d,Fin.prod_univ_succ,pow_two]
  rw [prod,mul_comm]

end MatrixCorrection

/-- One actual indicator correction gains order ten on top of its actual
four-node cofactor's order six. A missing overlap is handled by the zero lemma. -/
theorem one_shifted_correction_order {R K : Type*} [CommRing R] [DecidableEq K]
    (M : Matrix (Fin 5) (Fin 5) R[X]) (Z : Fin 5 → K) (hZ : Function.Injective Z)
    (y : K) (i j : Fin 5) (hit : Z i = y) (S : R[X]) (hS : S.eval 0 = 1)
    (shift : ℕ) (cofactor : (X : R[X])^6 ∣ (M.submatrix i.succAbove j.succAbove).det) :
    (X : R[X])^16 ∣ (oneCorrectionColumn M Z y j (shiftedCorrection S shift)).det := by
  rw [one_correction_hit M Z hZ y i j _ hit,mul_assoc]
  have both : (X : R[X])^16 ∣
      shiftedCorrection S shift * (M.submatrix i.succAbove j.succAbove).det := by
    change X^(10+6) ∣ _
    rw [pow_add]
    exact mul_dvd_mul (shifted_correction_order S hS shift) cofactor
  exact dvd_mul_of_dvd_right both _

/-- No incidence condition is needed for two corrections, even if either
indicator column is zero or the two selected coordinates coincide. -/
theorem two_shifted_correction_order {R K : Type*} [CommRing R] [DecidableEq K]
    (M : Matrix (Fin 5) (Fin 5) R[X]) (Z : Fin 5 → K) (y0 y1 : K)
    (S : R[X]) (hS : S.eval 0 = 1) (shift : ℕ) :
    (X : R[X])^20 ∣ (twoCorrectionColumns M Z y0 y1 (shiftedCorrection S shift)).det := by
  rw [two_correction_factor,pow_two]
  have both : (X : R[X])^20 ∣ shiftedCorrection S shift * shiftedCorrection S shift := by
    change X^(10+10) ∣ _
    rw [pow_add]
    exact mul_dvd_mul (shifted_correction_order S hS shift) (shifted_correction_order S hS shift)
  exact dvd_mul_of_dvd_left both _

end RF.CyclicRootRoles.At22.ZeroRepeat

end
