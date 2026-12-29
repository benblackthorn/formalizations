module

public import Cyc22L198Balance
public import Cyc22L198Quotient

public section

namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
noncomputable section

/- An explicit set argument to the span API; its span is definitionally the indicated critical
ideal in the boundary identity. -/
/-- Generating equations for the normalized critical chart ideal. -/
@[expose] def chartRows (w : Weight) : Set Chart :=
  {p : Chart |
    p = xVar 0 - 1 ∨
    (∃ m : Mark, p = chartForm m * inverseVar m - 1) ∨
    (∃ i : G, i ≠ 0 ∧ p = logarithmic w i)}

theorem chart_span (w : Weight) : Ideal.span (chartRows w) = criticalIdeal w := rfl

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem form_read (z : Slot → R) (m : Mark) :
    MvPolynomial.aeval z (chartForm m) = value (fun i => z (.inl i)) m := by
  simp only [chartForm, value, xVar, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]

theorem log_read (w : Weight) (z : Slot → R) (i : G) :
    MvPolynomial.aeval z (logarithmic w i) =
      gradient (weightBy w (fun m => z (.inr m))) i := by
  simp only [logarithmic, inverseVar, gradient, weightBy, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm (algebraMap ℂ R (w m)), mul_assoc]

theorem chart_rows (w : Weight) (z : Slot → R) :
    (∀ p ∈ chartRows w, MvPolynomial.aeval z p = 0) ↔
    z (.inl 0) = 1 ∧
    (∀ m : Mark, value (fun i => z (.inl i)) m * z (.inr m) = 1) ∧
    (∀ i : G, i ≠ 0 → gradient (weightBy w (fun m => z (.inr m))) i = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have t := h (xVar 0 - 1) (Or.inl rfl)
      simpa only [map_sub, map_one, xVar, MvPolynomial.aeval_X, sub_eq_zero] using t
    · intro m
      have t := h (chartForm m * inverseVar m - 1) (Or.inr (Or.inl ⟨m, rfl⟩))
      simpa only [map_sub, map_one, map_mul, form_read, inverseVar, MvPolynomial.aeval_X,
        sub_eq_zero] using t
    · intro i hi
      rw [← log_read]
      exact h _ (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  rintro ⟨anchor, prod, grad⟩ p hp
  rcases hp with h | ⟨m, h⟩ | ⟨i, hi, h⟩
  · rw [h, map_sub, map_one, xVar, MvPolynomial.aeval_X, anchor, sub_self]
  · rw [h, map_sub, map_one, map_mul, form_read, inverseVar, MvPolynomial.aeval_X, prod,
      sub_self]
  · rw [h, log_read, grad i hi]

/-- Coordinate classes modulo the literal critical ideal. -/
abbrev literal (w : Weight) : Slot → Fibre w := slot (criticalIdeal w)

theorem literal_rows (w : Weight) :
    literal w (.inl 0) = 1 ∧
    (∀ m : Mark, value (fun i => literal w (.inl i)) m * literal w (.inr m) = 1) ∧
    (∀ i : G, i ≠ 0 → gradient (weightBy w (fun m => literal w (.inr m))) i = 0) := by
  apply (chart_rows w (literal w)).mp
  intro p hp
  apply killed (criticalIdeal w) p
  rw [← chart_span]
  exact Ideal.subset_span hp

end
end RF.CyclicRootRoles.At22.CompareAtlas
