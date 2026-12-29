module

public import Cyc22L198OutsideMember

import Cyc22L198CutDirection
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

namespace RF.CyclicRootRoles.At22
open scoped BigOperators Classical
noncomputable section

/-- At the original ray representative, the outside polynomial reads the
negative incident charge. The valuation's reciprocal and product slots
do not enter this evaluation. -/
theorem outside_sum_at (h : Weight) (r : Mask) (u : Vec) (y : MovingSlot → ℂ)
    (hx : ∀ i : G, y (some (some (.inl i))) = u i)
    (size : r.1.card = r.2.card) (hb : balanced h) :
    (let O : Finset Mark := Finset.univ.filter fun j => ¬ selected r j
     MvPolynomial.eval y (∑ j ∈ O, movingWeight h j *
       MvPolynomial.C (form j u) * (∏ k ∈ O.erase j, movingForm k))) =
    -(y none * (∑ j : Mark, if selected r j then h j else 0)) *
       (∏ k ∈ (Finset.univ.filter fun j : Mark => ¬ selected r j), form k u) := by
  let O : Finset Mark := Finset.univ.filter fun j => ¬ selected r j
  let D : ℂ := ∏ j ∈ O, form j u
  have form_read (j : Mark) : MvPolynomial.eval y (movingForm j) = form j u := by
    simp only [movingForm, form, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, position, MvPolynomial.eval_X, hx]
  have weight_read (j : Mark) :
      MvPolynomial.eval y (movingWeight h j) = central j + y none * h j := by
    simp only [movingWeight, epsVar, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
  have outside (v : Weight) (bal : balanced v) :
      (∑ j ∈ O, v j) = -(∑ j : Mark, if selected r j then v j else 0) := by
    apply eq_neg_of_add_eq_zero_left
    simp only [O, Finset.sum_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j : Mark, v j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : selected r j <;> simp [hj]
      _ = 0 := bal
  change MvPolynomial.eval y
      (∑ j ∈ O, movingWeight h j * MvPolynomial.C (form j u) *
        (∏ k ∈ O.erase j, movingForm k)) =
    -(y none * (∑ j : Mark, if selected r j then h j else 0)) * D
  rw [MvPolynomial.eval_sum]
  calc
    _ = ∑ j ∈ O, (central j + y none * h j) * D := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_prod, weight_read, form_read]
      rw [mul_assoc, Finset.mul_prod_erase O (fun k => form k u) hj]
    _ = _ := by
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [outside central Literal.central_total, Literal.central_cut size, neg_zero, zero_add,
        outside h hb, mul_neg]

/-- Nonzero at that representative in a noncentral charged fibre. -/
theorem outside_sum_at_ne (h : Weight) (r : Mask) (u : Vec) (y : MovingSlot → ℂ)
    (hx : ∀ i : G, y (some (some (.inl i))) = u i)
    (he : y none ≠ 0) (hu : zerosAt r u) (hp : proper r) (hf : flat r)
    (size : r.1.card = r.2.card) (hh : charged h) :
    (let O : Finset Mark := Finset.univ.filter fun j => ¬ selected r j
     MvPolynomial.eval y (∑ j ∈ O, movingWeight h j *
       MvPolynomial.C (form j u) * (∏ k ∈ O.erase j, movingForm k))) ≠ 0 := by
  rw [outside_sum_at h r u y hx size hh.1]
  apply mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero he (hh.2 r hp hf size)))
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj hz
  exact (Finset.mem_filter.mp hj).2 ((hu j).mp hz)

end
end RF.CyclicRootRoles.At22
