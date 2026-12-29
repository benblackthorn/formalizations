module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHP9.Printed
open scoped ComplexConjugate

variable {I : Type}

/-- Equivalence of two phase matrices by row and column permutations and unit phases. -/
structure Link (A B : Matrix I I ℂ) where
  /-- Row permutation reading the second matrix in the first matrix's order. -/
  R : Equiv.Perm I
  /-- Column permutation reading the second matrix in the first matrix's order. -/
  C : Equiv.Perm I
  /-- Row multipliers in the phase equivalence. -/
  L : I → ℂ
  /-- Column multipliers in the phase equivalence. -/
  T : I → ℂ
  /-- Each row multiplier has modulus one. -/
  left : ∀ i, L i * conj (L i) = 1
  /-- Each column multiplier has modulus one. -/
  right : ∀ j, T j * conj (T j) = 1
  /-- The two matrices agree after applying both permutations and both sets of phases. -/
  entry : ∀ i j, A i j = L i * T j * B (R i) (C j)

namespace Link
variable {A B : Matrix I I ℂ} (e : Link A B)

theorem active (i k : I) : e.L i * conj (e.L k) ≠ 0 := by
  apply mul_ne_zero
  · intro h
    simpa only [h, zero_mul, zero_ne_one] using e.left i
  · intro h
    simpa only [h, mul_zero, zero_ne_one] using e.left k

theorem quotient (i k j : I) :
    A i j * conj (A k j) = (e.L i * conj (e.L k)) *
      (B (e.R i) (e.C j) * conj (B (e.R k) (e.C j))) := by
  rw [e.entry i j, e.entry k j, map_mul, map_mul]
  calc
    _ = (e.L i * conj (e.L k)) *
        (B (e.R i) (e.C j) * conj (B (e.R k) (e.C j))) *
        (e.T j * conj (e.T j)) := by ring
    _ = _ := by rw [e.right j, mul_one]

variable [Fintype I]

theorem weighted (i k : I) (w : I → ℂ) :
    (∑ j, A i j * conj (A k j) * w (e.C j)) =
    (e.L i * conj (e.L k)) * ∑ j, B (e.R i) j * conj (B (e.R k) j) * w j := by
  let f := fun j => B (e.R i) j * conj (B (e.R k) j) * w j
  calc
    _ = ∑ j, (e.L i * conj (e.L k)) * f (e.C j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [e.quotient i k j, mul_assoc]
    _ = _ := by rw [← Finset.mul_sum, Equiv.sum_comp e.C f]

end Link
end BHP9.Printed
end
