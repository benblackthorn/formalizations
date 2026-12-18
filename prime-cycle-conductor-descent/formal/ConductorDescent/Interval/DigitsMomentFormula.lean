module

public import ConductorDescent.Interval.DigitsMoment

/-!
# Separating the marked occurrence in the time moment

Replacing each count by the completed count gives a term
depending only on the grade. The two correction terms compare
opposite exponents.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {Q : Type v} [AddCommGroup Q]
  {a : G → Fin 49} {m : Fin 7 → ℕ}

private theorem plus (x j : Fin 49) : grade (x + j) = grade x + grade j := by
  have h : ∀ x j, grade (x + j) = grade x + grade j := by decide +kernel
  exact h x j

/-- The contribution from completed multiplicities. -/
@[expose]
def response (a : G → Fin 49) (m : Fin 7 → ℕ) (p : G → Q) (d : Fin 7) : Q :=
  (∑ x, m (grade (a x) + d) • p x) - (∑ x, m (grade (a x) - d) • p x)

private theorem forward (h : Uniform (adjoin a) m) (p : G → Q) (j : Fin 49) :
    (∑ y, (sites a (a y + j)).card • p y) + moment a p (-j) =
      ∑ y, m (grade (a y) + grade j) • p y := by
  rw [moment, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← plus, ← h.row, add_smul, ite_smul, one_smul, zero_smul]
  simp only [add_eq_zero_iff_eq_neg]

private theorem backward (h : Uniform (adjoin a) m) (p : G → Q) (j : Fin 49) :
    (∑ x, (sites a (a x - j)).card • p x) + moment a p j =
      ∑ x, m (grade (a x) - grade j) • p x := by
  rw [moment, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← grade_sub, ← h.row, add_smul, ite_smul, one_smul, zero_smul]
  simp only [sub_eq_zero]

theorem Uniform.moment_formula [Group G] (h : Uniform (adjoin a) m)
    (π : G →* Multiplicative Q) (j : Fin 49) :
    (∑ t, column a t j • (π t).toAdd) =
      response a m (fun x => (π x).toAdd) (grade j) +
        (moment a (fun x => (π x).toAdd) j - moment a (fun x => (π x).toAdd) (-j)) := by
  rw [lag_moment, response, ← forward h, ← backward h]
  abel

end ConductorDescent.Interval.Digits
