module

public import Cyc22PrimeInterpolation
public import Cyc22RankTwentyDisjointHankelPlane
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.FieldTheory.Finite.Basic

public section

/-! A smaller reduced word is supplied in its three quadratic coefficients. For each vector of
coefficients in the supplied plane, the larger reduced polynomial is supplied of degree at most
seven with the same values as the product of the sign and the smaller word. No choice of actual
signs, lift, or plane is made. Against any power of degree at most two the larger word sums to
zero: its evaluated degree is at most nine, and Mathlib's finite field power-sum theorem
includes the constant term (11=0). No Newton/coset, characteristic-zero, rank exclusion, data,
or build. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- All non-high powers, including the constant monomial, have zero
sum over the whole residue field. No scalar enumeration is used. -/
theorem c22Rank20_zmod11_power_sum_eq_zero (n : ℕ) (hn : n ≤ 9) :
    (∑ x : ZMod 11, x^n) = 0 :=
  FiniteField.sum_pow_lt_card_sub_one (ZMod 11) n (by rw [ZMod.card]; omega)

theorem c22Rank20_eval_degree_seven_mul_power_le_two_sum_zero
    (A : Polynomial (ZMod 11)) (hDegree : A.natDegree ≤ 7) (k : ℕ) (hk : k ≤ 2) :
    (∑ x : ZMod 11, A.eval x * x^k) = 0 := by
  have hBound : A.natDegree < 8 := by omega
  calc
    _ = ∑ x : ZMod 11, ∑ j ∈ Finset.range 8, A.coeff j * x^(j+k) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Polynomial.eval_eq_sum_range' hBound x,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by simp only [pow_add,mul_assoc])
    _ = ∑ j ∈ Finset.range 8, ∑ x : ZMod 11, A.coeff j * x^(j+k) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range 8, A.coeff j * (∑ x : ZMod 11, x^(j+k)) := by
      simp only [Finset.mul_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j < 8 := Finset.mem_range.mp hj
      rw [c22Rank20_zmod11_power_sum_eq_zero (j+k) (by omega),mul_zero]

/-- Moment indexing is the same as the later Hankel row: no missing
site or sign reversal is introduced here. -/
@[expose] def c22Rank20DisjointSignMoment (eps : ZMod 11 → ZMod 11) (k : ℕ) : ZMod 11 :=
  ∑ x : ZMod 11, eps x * x^k

/-- The degree-at-most-seven sign representation for every quadratic
word in P produces all three vanishing Hankel functionals on P. -/
theorem c22Rank20_disjointSignPlane_annihilates_hankel
    (eps : ZMod 11 → ZMod 11) (P : Submodule (ZMod 11) (Fin 3 → ZMod 11))
    (hSign : ∀ c ∈ P, ∃ A : Polynomial (ZMod 11), A.natDegree ≤ 7 ∧
      ∀ x : ZMod 11, A.eval x = eps x * (∑ j : Fin 3, c j * x^j.val)) :
    ∀ c ∈ P, ∀ i : Fin 3,
        (∑ j : Fin 3, c j * c22Rank20DisjointSignMoment eps (i.val+j.val)) = 0 := by
  intro c hc i
  obtain ⟨A,hDegree,hValues⟩ := hSign c hc
  have hi : i.val ≤ 2 := by have h := i.isLt; omega
  calc
    _ = ∑ j : Fin 3, ∑ x : ZMod 11, c j * (eps x * x^(i.val+j.val)) := by
      simp only [c22Rank20DisjointSignMoment,Finset.mul_sum]
    _ = ∑ x : ZMod 11, ∑ j : Fin 3, c j * (eps x * x^(i.val+j.val)) := Finset.sum_comm
    _ = ∑ x : ZMod 11, A.eval x * x^i.val := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hValues x,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [pow_add]
      ring
    _ = 0 := c22Rank20_eval_degree_seven_mul_power_le_two_sum_zero A hDegree i.val hi

/-- Direct local receiver for the supplied rank-two plane and sign
realization. Normalization m_0=1 is still a supplied literal scalar
fact, not an assumed geometric progression. -/
theorem c22Rank20_disjointSignPlane_moments_geometric
    (eps : ZMod 11 → ZMod 11) (P : Submodule (ZMod 11) (Fin 3 → ZMod 11))
    (hDim : 2 ≤ Module.finrank (ZMod 11) P)
    (hZero : c22Rank20DisjointSignMoment eps 0 = 1)
    (hSign : ∀ c ∈ P, ∃ A : Polynomial (ZMod 11), A.natDegree ≤ 7 ∧
      ∀ x : ZMod 11, A.eval x = eps x * (∑ j : Fin 3, c j * x^j.val)) :
    let m := c22Rank20DisjointSignMoment eps
    m 2 = (m 1)^2 ∧ m 3 = (m 1)^3 ∧ m 4 = (m 1)^4 :=
  c22Rank20_hankel_moments_geometric (c22Rank20DisjointSignMoment eps) P hDim hZero
    (c22Rank20_disjointSignPlane_annihilates_hankel eps P hSign)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
