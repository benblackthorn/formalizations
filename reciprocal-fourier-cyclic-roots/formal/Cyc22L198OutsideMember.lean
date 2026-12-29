module

public import Cyc22L198Graph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace RF.CyclicRootRoles.At22
open scoped BigOperators Classical
noncomputable section

/-- The signed outside sum belongs to the original saturated chart,
before specializing the perturbation parameter or reducing the scheme. -/
theorem outside_sum_mem (h : Weight) (i : G) (m : Mark) (r : Mask)
    (u : Vec) (hu : zerosAt r u) :
    (let O : Finset Mark := Finset.univ.filter fun j => ¬ selected r j
     ∑ j ∈ O, movingWeight h j * MvPolynomial.C (form j u) *
       (∏ k ∈ O.erase j, movingForm k)) ∈ graphClosure h i m := by
  let O : Finset Mark := Finset.univ.filter fun j => ¬ selected r j
  let I := graphIdeal h i m
  let D : Ambient := ∏ j ∈ O, movingForm j
  let E (j : Mark) : Ambient := ∏ k ∈ O.erase j, movingForm k
  let A (j : Mark) : Ambient := MvPolynomial.C (form j u)
  let P (j : Mark) : Ambient := movingForm j * reciprocal j - gVar * movingWeight h j
  let R (a : G) : Ambient := ∑ j : Mark, MvPolynomial.C (coefficient j a) * reciprocal j
  let S : Ambient := ∑ j ∈ O, movingWeight h j * A j * E j
  have row (a : G) : R a ∈ I := by
    apply Ideal.subset_span
    exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))
  have pair (j : Mark) : P j ∈ I := by
    apply Ideal.subset_span
    exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  have weighted : (∑ j : Mark, A j * reciprocal j) =
      ∑ a : G, MvPolynomial.C (u a) * R a := by
    simp only [A, R, form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have outside : (∑ j ∈ O, A j * reciprocal j) =
      ∑ j : Mark, A j * reciprocal j := by
    simp only [O, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : selected r j
    · simp [hj, A, (hu j).mpr hj]
    · simp [hj]
  have annihilator : (∑ j ∈ O, A j * reciprocal j) ∈ I := by
    rw [outside, weighted]
    exact Submodule.sum_mem _ fun a _ => I.mul_mem_left _ (row a)
  have rawrel : (∑ j ∈ O, (A j * E j) * P j) ∈ I :=
    Submodule.sum_mem _ fun j _ => I.mul_mem_left _ (pair j)
  have poly : gVar * S =
      D * (∑ j ∈ O, A j * reciprocal j) - ∑ j ∈ O, (A j * E j) * P j := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have factor : movingForm j * E j = D := Finset.mul_prod_erase O movingForm hj
    rw [← factor]
    dsimp only [P]
    ring
  have raw : gVar * S ∈ I := by
    rw [poly]
    exact I.sub_mem (I.mul_mem_left D annihilator) rawrel
  change S ∈ graphClosure h i m
  apply Ideal.subset_span
  change ∃ n : ℕ, (epsVar * gVar) ^ n * S ∈ I
  refine ⟨1, ?_⟩
  rw [pow_one, mul_assoc]
  exact I.mul_mem_left epsVar raw

end
end RF.CyclicRootRoles.At22
