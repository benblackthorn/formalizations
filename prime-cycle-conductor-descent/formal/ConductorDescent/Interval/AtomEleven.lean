module

public import ConductorDescent.Interval.AtomSparse

/-!
# A shift moving at most four points

Use the sparse differences of a smallest minimizer a second time
to sharpen the bound for sets of size eleven.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [CommGroup G] [Fintype G] {A B T : Finset G}

omit [Fintype G] in
private theorem overlap_bound (b : B.card = 11) (d : G) (pos : 0 < cuts T T d) :
    22 ≤ (T * B).card + cuts B B d := by
  obtain ⟨x, hx⟩ := card_pos.mp pos
  obtain ⟨l, r⟩ := mem_filter.mp hx
  have sub (z : G) (hz : z ∈ T) : B * {z} ⊆ T * B := by
    rw [mul_comm]
    exact mul_subset_mul_right (singleton_subset_iff.mpr hz)
  have bound := card_le_card (union_subset (sub _ r) (sub _ l))
  have total := card_union_add_card_inter (B * {x * d}) (B * {x})
  rw [intersection, show x * d * x⁻¹ = d by rw [mul_comm x d, mul_inv_cancel_right],
    card_mul_singleton, card_mul_singleton, b] at total
  omega

theorem low_cross (n : Fintype.card G = 43) (a : A.card = 11) (b : B.card = 11)
    (small : (A * B).card ≤ 22) : ∃ d : G, d ≠ 1 ∧ cross B d ≤ 4 := by
  have good : Admissible B A := ⟨by omega, by omega⟩
  obtain ⟨T, m⟩ := smallest (card_pos.mp (by omega : 0 < B.card)) good
  have bound := m.lower A good
  have thin := m.small b (by decide) (by decide) (by decide) n (by omega)
  have size := at_most_four m n b (fun d _ hd => by
    have := overlap_bound b d hd
    omega)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp m.admissible.1
  have pos : 0 < cuts T T (x * y⁻¹) := by
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, by
      rw [← mul_assoc, mul_comm y, mul_inv_cancel_right]
      exact hx⟩⟩
  have := overlap_bound b _ pos
  have := cross_add_overlap B (x * y⁻¹)
  exact ⟨x * y⁻¹, fun eq => ne (mul_inv_eq_one.mp eq), by omega⟩

end ConductorDescent.Interval.Atom
