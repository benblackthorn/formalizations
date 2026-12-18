module

public import ConductorDescent.Interval.PrismColumns

/-!
# Pooled Fourier equations

The correction present at every time cancels. At nonzero
colour frequency the remaining peak has weight fifty-six.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

private theorem chi_join (d c : Fin 7) : join d c = 0 ↔ d = 0 ∧ c = 0 :=
  (by decide : ∀ d c, join d c = 0 ↔ d = 0 ∧ c = 0) d c

private theorem tau_zero : (∑ h, tau h⁻¹) = 0 := by
  rw [← (Multiplicative.ofAdd : Fin 3 ≃ Nine.Three).sum_comp (fun h => tau h⁻¹),
    Fin.sum_univ_three]
  decide +kernel

theorem pooled {A B : Grid} {D E : Strip} {p : Shape}
    (h : Diagram A B D E p) (d j : Fin 7) (ne : j ≠ 0) :
    column A d j + column B d j = if d = 0 then 56 else 0 := by
  obtain ⟨m,eq,_⟩ := h.projected
  have row (y : Nine.Three) (c : Fin 7) :
      (mass A y (join d c) : R) + mass B y (join d c) =
        m y d + ((if y = 1 ∧ d = 0 ∧ c = 0 then 56 else 0) -
          (if d = 0 ∧ c = 0 then 18 else 0)) := by
    have a := congrArg (Nat.cast : ℕ → R) (eq y (join d c))
    simp only [Nat.cast_add, grade_join, chi_join, Nat.cast_ite, Nat.cast_zero] at a
    rw [← add_sub_assoc]
    exact eq_sub_iff_add_eq.mpr a
  have lag (y : Nine.Three) :
      (∑ c, chi j c * ((mass A y (join d c) : R) + mass B y (join d c))) =
        if d = 0 then (if y = 1 then 56 else 0) - 18 else 0 := by
    simp only [row, mul_add, sum_add_distrib, ← sum_mul, chi_sum j ne, zero_mul, zero_add]
    by_cases z : d = 0
    · by_cases t : y = 1 <;> simp [z,t, mul_sub, sum_sub_distrib, chi_zero]
    simp [z]
  simp only [column, ← sum_add_distrib, ← mul_add, lag]
  by_cases z : d = 0
  · simp [z, mul_sub, sum_sub_distrib, tau_one, ← sum_mul, tau_zero]
  simp [z]

end ConductorDescent.Interval.Prism
