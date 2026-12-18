module

public import ConductorDescent.Interval.LastTotals

/-!
# Translations with many agreements

Two translates that agree often with the unshifted pair
also agree often with one another. At order twenty-six a
gap between twelve and thirty-four agreements makes the
upper range closed under quotients.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}

private theorem common (row : IsRow 1001 A) (t u : G) :
    powerCount 143 1 (products t A) + powerCount 143 1 (products u A) ≤
      Fintype.card G + powerCount 143 1 (products (t⁻¹ * u) A) := by
  have point (x : G) :
      (if A x ^ 143 = A (x * t) ^ 143 then 1 else 0) +
        (if A x ^ 143 = A (x * u) ^ 143 then 1 else 0) ≤
      1 + (if A (x * t) ^ 143 = A (x * u) ^ 143 then 1 else 0) := by
    by_cases a : A x ^ 143 = A (x * t) ^ 143
    · simp [a]
    simp only [ite_eq_right a, zero_add]
    split <;> omega
  have eq := Equiv.sum_comp (Equiv.mulRight t)
    (fun y => if A y ^ 143 = A (y * (t⁻¹ * u)) ^ 143 then (1 : ℕ) else 0)
  simp only [Equiv.coe_mulRight, mul_assoc, mul_inv_cancel_left] at eq
  have total := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, eq] at total
  simpa only [products, powerCount_row, power_eq_one row] using total

theorem large_subgroup (a : IsRow 1001 A) (b : IsRow 1001 B) (n : Fintype.card G = 26)
    (gap : ∀ t ∈ off G, hits A B t 1 = 12 ∨ hits A B t 1 = 34) :
    ∃ K : Subgroup G, ∀ t : G, t ∈ K ↔ 34 ≤ hits A B t 1 := by
  have id : 34 ≤ hits A B 1 1 := by
    rw [hits, diagonal a, diagonal b, n, ite_eq_left (rfl : (1 : ℂ) = 1)]
    decide
  have closed {t u : G} (ht : 34 ≤ hits A B t 1) (hu : 34 ≤ hits A B u 1) :
      34 ≤ hits A B (t⁻¹ * u) 1 := by
    by_cases e : t⁻¹ * u = 1
    · exact e ▸ id
    have := gap _ (mem_erase.mpr ⟨e, mem_univ _⟩)
    have := common a t u
    have := common b t u
    unfold hits at *
    omega
  have inv {t : G} (ht : 34 ≤ hits A B t 1) : 34 ≤ hits A B t⁻¹ 1 := by
    simpa only [mul_one] using closed ht id
  refine ⟨{ carrier := {t | 34 ≤ hits A B t 1}
            one_mem' := id
            inv_mem' := inv
            mul_mem' := ?_ }, fun _ => Iff.rfl⟩
  intro t u ht hu
  exact (inv_inv t ▸ closed (inv ht) hu)

end ConductorDescent.Interval.Last
