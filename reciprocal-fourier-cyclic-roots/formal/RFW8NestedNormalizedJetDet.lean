module

public import RFW8NestedCoeffDet
public import RFW8NestedJetAlgebra
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators

/-- The eleven exact inverse factorials, all units in F11. -/
@[expose] def invFact (k : ℕ) : K :=
  match k with
  | 0 => 1
  | 1 => 1
  | 2 => 6
  | 3 => 2
  | 4 => 6
  | 5 => 10
  | 6 => 9
  | 7 => 6
  | 8 => 9
  | 9 => 1
  | 10 => 10
  | _ => 0

/-- Abstract coefficient coordinates read from two actual Vandermonde
quotient arrays. The indices k≥5 are free variables in the following
polynomial identities, not physical points or rank labels. -/
@[expose] def normalJet (a b : ℕ → ℕ → K) :
    Matrix (Fin 5) (Fin 5) (ℕ → K) :=
  fun i j r =>
    if r=0 then
      if i=j then invFact i.val else 0
    else if 5≤r+i.val ∧ r+i.val≤10 then
      invFact (r+i.val)*a (r+i.val) i.val*b (r+i.val) j.val
    else 0

/-- Product of corresponding entries in two coefficient arrays. -/
@[expose] def oneRead (a b : ℕ → ℕ → K) (k i : ℕ) : K :=
  a k i*b k i

/-- Product of matching two-by-two determinants in the two arrays. -/
@[expose] def twoRead (a b : ℕ → ℕ → K) (i j k l : ℕ) : K :=
  (a k i*a l j-a l i*a k j)*(b k i*b l j-b l i*b k j)

/-- The low normalized determinant coefficients in free remainder
coordinates. Every retained group is a literal algebraic expression. -/
@[expose] def genericH (a b : ℕ → ℕ → K) (r : ℕ) : K :=
  match r with
  | 0 => 1
  | 1 => 9*oneRead a b 5 4
  | 2 => 7*oneRead a b 6 4+5*oneRead a b 5 3
  | 3 => oneRead a b 7 4+10*oneRead a b 6 3+9*oneRead a b 5 2
  | 4 => 7*oneRead a b 8 4+3*oneRead a b 7 3+
      2*twoRead a b 3 4 5 6+7*oneRead a b 6 2+10*oneRead a b 5 1
  | 5 => 2*oneRead a b 9 4+10*oneRead a b 8 3+
      5*twoRead a b 3 4 5 7+oneRead a b 7 2+
      8*twoRead a b 2 4 5 6+9*oneRead a b 6 1+10*oneRead a b 5 0
  | 6 => 9*oneRead a b 10 4+6*oneRead a b 9 3+
      2*twoRead a b 3 4 5 8+10*twoRead a b 3 4 6 7+
      7*oneRead a b 8 2+9*twoRead a b 2 4 5 7+
      2*twoRead a b 2 3 5 6+6*oneRead a b 7 1+
      4*twoRead a b 1 4 5 6+9*oneRead a b 6 0
  | _ => 0

theorem generic_H_read (u v : FiveCode) (r : Fin 7) :
    genericH (remAt u) (remAt v) r.val = H u v r.val := by
  fin_cases r <;> rfl

/-- Direct low determinant coefficient grouping, no coefficient
weight, Vandermonde, or evaluated determinant is a premise.
The scale 6 is product_{i<5}(i!)^{-1} in F11. -/
theorem normal_coeff_zero (a b : ℕ → ℕ → K) :
    coeffDet 5 (normalJet a b) 0 = 6*genericH a b 0 := by
  simp [coeffDet,normalJet,invFact,genericH,Matrix.submatrix,
    Fin.sum_univ_succ,Fin.succAbove]; decide

section

private theorem coefficientStep (n : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) (ℕ → K)) (r : ℕ) :
    coeffDet (n+1) A r =
      ∑ j : Fin (n+1), (-1 : K)^j.val *
        ∑ k ∈ Finset.range (r+1), A 0 j k *
          coeffDet n (A.submatrix Fin.succ j.succAbove) (r-k) := by
  rw [coeffDet]

-- Simplify each Laplace expansion before proceeding to the smaller minors.
attribute [local simp] normalJet invFact genericH oneRead twoRead
  Matrix.submatrix Fin.sum_univ_succ Finset.sum_range_succ Fin.succAbove

theorem normal_coeff_one (a b : ℕ → ℕ → K) :
    coeffDet 5 (normalJet a b) 1 = 6*genericH a b 1 := by
  simp [coefficientStep 4]
  simp [coefficientStep 3]
  simp [coefficientStep 2]
  simp [coefficientStep 1]
  simp [coefficientStep 0]
  simp [coeffDet]
  grind only

theorem normal_coeff_two (a b : ℕ → ℕ → K) :
    coeffDet 5 (normalJet a b) 2 = 6*genericH a b 2 := by
  simp [coefficientStep 4]
  simp [coefficientStep 3]
  simp [coefficientStep 2]
  simp [coefficientStep 1]
  simp [coefficientStep 0]
  simp [coeffDet]
  grind only

theorem normal_coeff_three (a b : ℕ → ℕ → K) :
    coeffDet 5 (normalJet a b) 3 = 6*genericH a b 3 := by
  simp [coefficientStep 4]
  simp [coefficientStep 3]
  simp [coefficientStep 2]
  simp [coefficientStep 1]
  simp [coefficientStep 0]
  simp [coeffDet]
  grind only

theorem normal_coeff_four (a b : ℕ → ℕ → K) :
    coeffDet 5 (normalJet a b) 4 = 6*genericH a b 4 := by
  simp [coefficientStep 4]
  simp [coefficientStep 3]
  simp [coefficientStep 2]
  simp [coefficientStep 1]
  simp [coefficientStep 0]
  simp [coeffDet]
  grind only

theorem normal_coeff_five (a b : ℕ → ℕ → K) :
    coeffDet 5 (normalJet a b) 5 = 6*genericH a b 5 := by
  simp [coefficientStep 4]
  simp [coefficientStep 3]
  simp [coefficientStep 2]
  simp [coefficientStep 1]
  simp [coefficientStep 0]
  simp [coeffDet]
  grind only

theorem normal_coeff_six (a b : ℕ → ℕ → K) :
    coeffDet 5 (normalJet a b) 6 = 6*genericH a b 6 := by
  simp [coefficientStep 4]
  simp [coefficientStep 3]
  simp [coefficientStep 2]
  simp [coefficientStep 1]
  simp [coefficientStep 0]
  simp [coeffDet]
  grind only

end

theorem normal_coeff_read (a b : ℕ → ℕ → K) (r : Fin 7) :
    coeffDet 5 (normalJet a b) r.val = 6*genericH a b r.val := by
  fin_cases r
  · exact normal_coeff_zero a b
  · exact normal_coeff_one a b
  · exact normal_coeff_two a b
  · exact normal_coeff_three a b
  · exact normal_coeff_four a b
  · exact normal_coeff_five a b
  · exact normal_coeff_six a b

/-- Matrix of polynomial expansions through degree ten in the normalized coordinates. -/
@[expose] noncomputable def normalPolynomial (a b : ℕ → ℕ → K) :
    Matrix (Fin 5) (Fin 5) K[X] :=
  fun i j => ∑ r ∈ Finset.range 11, C (normalJet a b i j r)*X^r

theorem normal_polynomial_coeff (a b : ℕ → ℕ → K) (i j : Fin 5) (r : ℕ) :
    (normalPolynomial a b i j).coeff r = normalJet a b i j r := by
  unfold normalPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hr : r<11
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp [Finset.mem_range,hr]
  · have zero : normalJet a b i j r = 0 := by
      have hn : r≠0 := by omega
      have hlarge : ¬ (5≤r+i.val ∧ r+i.val≤10) := by omega
      simp [normalJet,hn,hlarge]
    rw [zero]
    apply Finset.sum_eq_zero
    intro k hk
    have ne : r≠k := by have := Finset.mem_range.mp hk; omega
    simp [ne]

theorem normalized_det_coefficient (u v : FiveCode) (r : Fin 7) :
    (normalPolynomial (remAt u) (remAt v)).det.coeff r.val =
      6*H u v r.val := by
  rw [coeff_det_read]
  have h : (normalPolynomial (remAt u) (remAt v)).map
      (fun p r => p.coeff r) = normalJet (remAt u) (remAt v) := by
    ext i j r
    exact normal_polynomial_coeff _ _ i j r
  rw [h,normal_coeff_read,generic_H_read]

end RF.Central11.W8Nested
