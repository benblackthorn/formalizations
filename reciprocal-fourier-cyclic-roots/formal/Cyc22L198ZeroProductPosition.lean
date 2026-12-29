module

public import Cyc22L198Graph

public section

namespace RF.CyclicRootRoles.At22
open scoped BigOperators Classical
noncomputable section

/-- On the original affine chart, at common product zero, retaining
every incident reciprocal forces the primal position to be the
normalized common-kernel representative. -/
theorem position_eq_of_raw_zero_product
    (h : Weight) (i : G) (m : Mark) (r : Mask) (u : Vec)
    (y : MovingSlot → ℂ)
    (raw : ∀ p ∈ graphIdeal h i m, MvPolynomial.eval y p = 0)
    (g0 : y (some none) = 0)
    (live : ∀ j : Mark, selected r j → y (some (some (.inr j))) ≠ 0)
    (line : ∀ x : Vec, commonZero r x → ∃ a : ℂ, ∀ k : G, x k = a * u k)
    (ui : u i = 1) :
    ∀ k : G, y (some (some (.inl k))) = u k := by
  let x : Vec := fun k => y (some (some (.inl k)))
  have form_read (j : Mark) : MvPolynomial.eval y (movingForm j) = form j x := by
    simp only [movingForm, form, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, position, MvPolynomial.eval_X, x]
  have zero : commonZero r x := by
    intro j hj
    have eqn : movingForm j * reciprocal j - gVar * movingWeight h j ∈
        graphIdeal h i m := by
      apply Ideal.subset_span
      exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
    have z := raw _ eqn
    rw [map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
      form_read j, gVar, MvPolynomial.eval_X, g0, zero_mul, sub_zero,
      reciprocal, MvPolynomial.eval_X] at z
    exact (mul_eq_zero.mp z).resolve_right (live j hj)
  have pivot : position i - 1 ∈ graphIdeal h i m := by
    apply Ideal.subset_span
    exact Or.inl rfl
  have xi : x i = 1 := by
    have z := raw _ pivot
    apply sub_eq_zero.mp
    simpa only [map_sub, map_one, position, MvPolynomial.eval_X, x] using z
  obtain ⟨a, ha⟩ := line x zero
  have a_one : a = 1 := by
    simpa only [xi, ui, mul_one] using (ha i).symm
  intro k
  change x k = u k
  rw [ha k, a_one, one_mul]

end
end RF.CyclicRootRoles.At22
