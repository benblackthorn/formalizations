module

public import ConductorDescent.Interval.Upper.EdgePrice

/-!
# Summing over all the outside labels

The two rows have twelve directed edges between cycles and
twelve more edges incident to singletons. Multiplicities of
coincident labels are counted separately.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}

variable [Group G]

theorem per_label (hk : k ≠ 0) (ha : IsRow k A) (hb : IsRow k B)
    (left : Blocks r A) (right : Blocks r B) (pos : 0 < r) (many : 3 * j < r)
    (size : Fintype.card G = 3 * r + 1) (ne : z ≠ 1)
    (lag : ∀ t, t ≠ 1 → ∃ m, powerCount r z (rowBag (correctedList A B t)) = j + r * m) :
    2 * j ≤ j * (edges left.label z full + edges right.label z full) +
      (edges left.label z single + edges right.label z single) := by
  let f (t : G) := powerCount r z (products t A) + powerCount r z (products t B)
  refine price pos many size f ?_ ?_ ?_ ?_
  · simp only [f, at_identity hk ha ne, at_identity hk hb ne, add_zero]
  · simp only [f, sum_add_distrib, left.total hk ha ne, right.total hk hb ne]
    ring
  · intro t
    have cap := Nat.add_le_add (left.lag_le hk ha ne t) (right.lag_le hk hb ne t)
    rw [add_add_add_comm, ← mul_add] at cap
    exact cap
  intro t nt
  simpa only [Time.corrected_power, ite_eq_right (Ne.symm ne), zero_add] using lag t nt

theorem total_limit (hk : k ≠ 0) (ha : IsRow k A) (hb : IsRow k B)
    (left : Blocks r A) (right : Blocks r B) (pos : 0 < r) (many : 3 * j < r)
    (size : Fintype.card G = 3 * r + 1)
    (U : Finset ℂ) (one : 1 ∉ U)
    (lag : ∀ z ∈ U, ∀ t, t ≠ 1 →
      ∃ m, powerCount r z (rowBag (correctedList A B t)) = j + r * m) :
    U.card * (2 * j) ≤ j * (6 + 6) + (6 + 6) := by
  have charge := sum_le_sum (s := U) fun z hz =>
    per_label hk ha hb left right pos many size (ne_of_mem_of_not_mem hz one) (lag z hz)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib] at charge
  refine charge.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_))
    (Nat.add_le_add ?_ ?_))
  · exact six _ left.nz _ one _ (.inl rfl)
  · exact six _ right.nz _ one _ (.inl rfl)
  · exact six _ left.nz _ one _ (.inr rfl)
  · exact six _ right.nz _ one _ (.inr rfl)

end ConductorDescent.Interval.Upper
