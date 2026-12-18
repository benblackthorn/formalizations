module

public import ConductorDescent.Interval.AtomOverlap
import ConductorDescent.Interval.AtomDrop
import ConductorDescent.Interval.CrossTotals

/-!
# Two successive full incidences cannot be the whole bin

The support of either product has size at most twice the prime.
Use a high overlap of the middle set to force a period. The total
mass of the pooled counts is coprime to the group order.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {p : ℕ} {G : Type u} [CommGroup G] [Fintype G] {A B C : Finset G}

private theorem product_bound (hp : 0 < p) (a : A.card = p) (b : B.card = p) (c : C.card = p)
    (dv : ∀ t, p ∣ cuts A B t + cuts B C t) : (A⁻¹ * B).card ≤ 2 * p := by
  have point (t : G) (ht : t ∈ A⁻¹ * B) : p ≤ cuts A B t + cuts B C t := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp ht
    obtain ⟨w, hw, rfl⟩ := mem_inv.mp hx
    have pos : 0 < cuts A B (w⁻¹ * y) :=
      card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, by simpa using hy⟩⟩
    exact Nat.le_of_dvd (by omega) (dv _)
  have low := sum_le_sum point
  have all := low.trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_const, smul_eq_mul, sum_add_distrib, cuts_sum, cuts_sum, a, b, c,
    ← two_mul, ← mul_assoc] at all
  exact Nat.le_of_mul_le_mul_right all hp

/-- The adjacent pair of incidences needed in the rank test. -/
theorem no_chain (pp : p.Prime) (lo : 11 ≤ p) (hi : p ≤ 17)
    (n : Fintype.card G = 4 * p - 1) (a : A.card = p) (b : B.card = p) (c : C.card = p)
    (dv : ∀ t, p ∣ cuts A B t + cuts B C t) : False := by
  have low := product_bound pp.pos a b c dv
  obtain ⟨d, ne, large⟩ := high_overlap pp lo hi n ((card_inv _).trans a) b low
  apply ne
  apply period_one (fun t => cuts A B t + cuts B C t) _
    (shift A B C dv large b (pp.odd_of_ne_two (by omega)))
  rw [sum_add_distrib, cuts_sum, cuts_sum, a, b, c, ← two_mul, ← mul_assoc]
  exact (end_coprime n).2.mul_left (end_coprime n).1

end ConductorDescent.Interval.Atom
