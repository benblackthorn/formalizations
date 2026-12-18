module

public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Excluding proportional polynomials

Proportional rows would cancel the endpoint pairing.
So would a row proportional to the opposite dual.
-/

public section

namespace ConductorDescent.HeightFactors

open Polynomial

variable {K : Type*} [Field K] {P Q R S : K[X]} {w : ℕ}

/-- Sum of the two products on the opposite corners of the coefficient arrays. -/
@[expose]
noncomputable def corners (w : ℕ) (P R : K[X]) : K :=
  P.coeff 0 * R.coeff w + P.coeff w * R.coeff 0

/-- A cancellation with nonzero endpoint pairing, at a positive common degree. -/
structure Distinct (w : ℕ) (P Q R S : K[X]) : Prop where
  pos : 0 < w
  first : P.natDegree = w
  second : Q.natDegree = w
  third : R.natDegree = w
  fourth : S.natDegree = w
  products : P * R + Q * S = 0
  separated : corners w P R + corners w Q S ≠ 0

theorem scalar (h : P ∣ Q) (hn : Q ≠ 0) (hd : Q.natDegree ≤ P.natDegree) :
    ∃ x, Q = C x * P := by
  obtain ⟨D, rfl⟩ := h
  have hp := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  rw [natDegree_mul hp hq] at hd
  exact ⟨D.coeff 0, by rw [mul_comm, ← eq_C_of_natDegree_eq_zero (p := D) (by omega)]⟩

theorem positive (hw : 0 < w) (hp : P.natDegree = w) : P ≠ 0 := by
  intro he
  rw [he, natDegree_zero] at hp
  exact hw.ne hp

theorem Distinct.direct (h : Distinct w P Q R S) : ¬P ∣ Q := by
  intro hd
  obtain ⟨x, hx⟩ := scalar hd (positive h.pos h.second) (h.second.trans h.first.symm).le
  have he : R = -(C x * S) := by
    apply mul_left_cancel₀ (positive h.pos h.first)
    rw [mul_neg, eq_neg_iff_add_eq_zero]
    simpa only [hx, mul_assoc, mul_left_comm, mul_comm] using h.products
  apply h.separated
  simp only [he, hx, corners, coeff_neg, coeff_C_mul]
  ring

theorem Distinct.opposite (h : Distinct w P Q R S) : ¬P ∣ S := by
  apply Distinct.direct (w := w) (R := R) (S := Q)
  refine ⟨h.pos, h.first, h.fourth, h.third, h.second, ?_, ?_⟩
  · rw [mul_comm S Q, h.products]
  simpa only [corners, mul_comm, add_comm, add_left_comm, add_assoc] using h.separated

end ConductorDescent.HeightFactors
