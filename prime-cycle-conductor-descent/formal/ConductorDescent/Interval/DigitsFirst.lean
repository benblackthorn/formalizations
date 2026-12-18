module

public import ConductorDescent.Interval.DigitsMomentFormula

/-!
# The first moment on an abelian quotient

The two added occurrences contribute twice the sum of all
projected lags. Inversion makes this sum zero after doubling,
so the comparison also holds at grade zero.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {Q : Type v} [AddCommGroup Q]
  {a b : G → Fin 49} {j k : Fin 49}

/-- Difference of the pooled time moments at two opposite exponents. -/
@[expose]
def first (a b : G → Fin 49) (p : G → Q) (j : Fin 49) : Q :=
  (moment a p j - moment a p (-j)) + (moment b p j - moment b p (-j))

private theorem cancel (π : G →* Multiplicative Q) (j : Fin 49) :
    (∑ t, (if j = 0 then 2 else 0 : ℕ) • (π t).toAdd) = 0 := by
  by_cases z : j = 0
  · rw [ite_eq_left z]
    have eq : (∑ t, (π t).toAdd) = -(∑ t, (π t).toAdd) := by
      rw [← sum_neg_distrib]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.inv G)]
      exact sum_congr rfl fun t _ => by rw [Equiv.inv_apply, map_inv]; rfl
    simp only [two_smul, sum_add_distrib]
    exact add_eq_zero_iff_eq_neg.mpr eq
  simp [z]

private theorem equal_columns (h : Admissible a b) (π : G →* Multiplicative Q)
    (same : grade j = grade k) :
    (∑ t, column a t j • (π t).toAdd) + (∑ t, column b t j • (π t).toAdd) =
    (∑ t, column a t k • (π t).toAdd) + (∑ t, column b t k • (π t).toAdd) := by
  apply add_right_cancel (b := (0 : Q))
  conv_lhs => rhs; rw [← cancel π j]
  conv_rhs => rhs; rw [← cancel π k]
  simp only [← sum_add_distrib, ← add_smul]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : t = 1
  · simp [e]
  obtain ⟨m, u⟩ := h.2.2 t e
  rw [u.lag, u.lag, same]

theorem Admissible.first_moment (h : Admissible a b) (π : G →* Multiplicative Q)
    (same : grade j = grade k) :
    first a b (fun x => (π x).toAdd) j = first a b (fun x => (π x).toAdd) k := by
  obtain ⟨l, left⟩ := h.1
  obtain ⟨r, right⟩ := h.2.1
  have e := equal_columns h π same
  simp only [left.moment_formula, right.moment_formula, same] at e
  rw [add_add_add_comm, add_add_add_comm (response _ _ _ _)
    (moment _ _ k - _) (response _ _ _ _)] at e
  exact add_left_cancel e

end ConductorDescent.Interval.Digits
