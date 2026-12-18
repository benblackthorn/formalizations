module

public import ConductorDescent.Interval.DigitsTests

/-!
# Projection of all corrected columns

Every nonidentity lag uses the eight-cycle law. The pooled
identity column has size fifty-four, or fifty-six after the
two corrections.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {H : Type v} [Fintype H] [Group H]
  {E : Type} [AddCommGroup E] [DecidableEq E] [Fintype E]

/-- The exact column equation on a quotient with fibre size F. -/
@[expose]
def Projected (F : ℕ) (A B : H → E → ℕ) (M : H → E → ℕ) : Prop :=
  ∀ h j, mass A h j + mass B h j + (if j = 0 then 2 * F else 0) =
    M h j + (if h = 1 ∧ j = 0 then 56 else 0)

theorem project (n : Fintype.card G = 27) {π : G →* H} (onto : Function.Surjective π)
    (a b : G → E) (f : G → E → ℕ) (zero : ∀ j, f 1 j = 0)
    (all : ∀ t, t ≠ 1 → ∀ j, column a t j + column b t j + (if j = 0 then 2 else 0) = f t j) :
    Projected (population π univ 1) (table π a) (table π b)
      (fun h j => ∑ t with π t = h, f t j) := by
  intro h j
  let S := univ.filter (fun t => π t = h)
  have per (t : G) :
      column a t j + column b t j + (if j = 0 then 2 else 0) =
        f t j + (if t = 1 then if j = 0 then 56 else 0 else 0) := by
    by_cases e : t = 1
    · subst t
      by_cases j0 : j = 0 <;> simp [column, zero, n, j0, Ne.symm]
    rw [ite_eq_right e, add_zero, all _ e]
  have eq := sum_congr (s₁ := S) rfl fun t _ => per t
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq' S 1] at eq
  have corrections :
      (∑ _ ∈ S, if j = 0 then 2 else 0 : ℕ) =
        if j = 0 then 2 * population π univ 1 else 0 := by
    have size : S.card = population π univ 1 := population_equal onto h
    rw [sum_const, size, smul_eq_mul, mul_ite, mul_zero, mul_comm]
  rw [corrections] at eq
  rw [← fibre_mass, ← fibre_mass]
  have mem : 1 ∈ S ↔ h = 1 := by simp [S, eq_comm]
  simp only [mem] at eq
  by_cases h1 : h = 1 <;> simpa only [S, h1, ↓reduceIte, true_and, false_and] using! eq

end ConductorDescent.Interval.Digits
