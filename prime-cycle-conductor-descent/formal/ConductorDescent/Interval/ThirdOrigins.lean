module

public import ConductorDescent.Interval.ThirdBinary

/-!
# The square sum of a row at the marked grade

Passing to the complement, reversing the lags and changing
the left origin have explicit effects on this statistic.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three}

/-- The set of actual sites in the marked grade. -/
@[expose]
def source (a : G → Fin 49) : Finset G := sites (grade ∘ a) 0

/-- Sum of squares of three fibre populations. -/
@[expose]
noncomputable def profile (π : G →* Nine.Three) (S : Finset G) : ℕ :=
  ∑ y, population π S y ^ 2

theorem width (n : Fintype.card G = 27) (onto : Function.Surjective π) (y : Nine.Three) :
    population π univ y = 9 := by
  have ord := card_quotient onto
  rw [Fintype.card_multiplicative, Fintype.card_fin] at ord
  rw [population_equal onto]
  omega

theorem profile_compl (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (S : Finset G) : profile π Sᶜ + 18*S.card = profile π S + 243 := by
  have step (y : Nine.Three) :
      population π Sᶜ y ^ 2 + 18 * population π S y = population π S y ^ 2 + 81 := by
    have eq := (population_compl π S y).trans (width n onto y)
    nlinarith [congrArg (· ^ 2) eq, congrArg (· * population π S y) eq]
  have total := sum_congr (s₁ := univ) rfl fun y _ => step y
  rw [sum_add_distrib, ← mul_sum, sum_population, sum_add_distrib,
    sum_const, card_univ, Fintype.card_multiplicative, Fintype.card_fin, smul_eq_mul] at total
  exact total

omit [Fintype G] in
theorem profile_view (π : G →* Nine.Three) (S : Finset G) (ε : Bool) :
    profile (view π ε) S = profile π S := by
  cases ε
  · rfl
  have eq (y : Nine.Three) : population (view π true) S y = population π S y⁻¹ := by
    refine congrArg card ?_
    ext x
    simp [view, inv_eq_iff_eq_inv]
  simp only [profile, eq]
  exact Equiv.sum_comp (Equiv.inv _) (fun y => population π S y ^ 2)

theorem square_origin (π : G →* Nine.Three) (a : G → Fin 49) (u : G)
    (p : Digits.Triple) :
    square (read (table π (grade ∘ rebase a u)) p).1 = profile π (source a) := by
  have eq : (∑ y, table π (grade ∘ rebase a u) y 0 ^ 2) = profile π (source a) := by
    simp only [rebase_table]
    exact Equiv.sum_comp (Equiv.mulLeft (π u))
      (fun y => population π (source a) y ^ 2)
  rw [← eq, Nine.three_sum]
  simp only [square, read, triple, mul_one, sq]

end ConductorDescent.Interval.Third
