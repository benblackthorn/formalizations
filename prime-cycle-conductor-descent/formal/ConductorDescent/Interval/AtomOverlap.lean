module

public import ConductorDescent.Interval.AtomFour

/-!
# A high overlap forced by a small product set

The minimizing set has two distinct points. Their translates of B
cannot overlap in less than half of B, by the upper bound from four
translates in the other direction.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {p : ℕ} {G : Type u} [CommGroup G] {A B : Finset G}

theorem intersection (B : Finset G) (x y : G) :
    (B * {x} ∩ (B * {y})).card = cuts B B (x * y⁻¹) := by
  symm
  apply card_bij (fun b _ => b * x)
  · intro b hb
    obtain ⟨u, v⟩ := mem_filter.mp hb
    refine mem_inter.mpr ⟨mul_mem_mul u (mem_singleton_self _), ?_⟩
    exact mem_mul.mpr ⟨_, v, _, mem_singleton_self _, by simp [← mul_assoc]⟩
  · exact fun _ _ _ _ e => mul_right_cancel e
  · intro z hz
    obtain ⟨l, r⟩ := mem_inter.mp hz
    obtain ⟨b, u, a, ha, rfl⟩ := mem_mul.mp l
    obtain rfl := mem_singleton.mp ha
    obtain ⟨c, v, d, hd, e⟩ := mem_mul.mp r
    obtain rfl := mem_singleton.mp hd
    exact ⟨b, mem_filter.mpr ⟨u, by rw [← mul_assoc, ← e, mul_inv_cancel_right]; exact v⟩, rfl⟩

variable [Fintype G]

theorem high_overlap (pp : p.Prime) (lo : 11 ≤ p) (hi : p ≤ 17)
    (n : Fintype.card G = 4 * p - 1) (a : A.card = p) (b : B.card = p)
    (small : (A * B).card ≤ 2 * p) :
    ∃ d : G, d ≠ 1 ∧ p ≤ 2 * cuts B B d := by
  have good : Admissible B A := ⟨by omega, by omega⟩
  obtain ⟨T, m⟩ := smallest (card_pos.mp (by omega : 0 < B.card)) good
  have h := m.lower A good
  have thin := m.small b pp lo hi n (by omega)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp m.admissible.1
  have sub (z : G) (hz : z ∈ T) : B * {z} ⊆ T * B := by
    rw [mul_comm]
    exact mul_subset_mul_right (singleton_subset_iff.mpr hz)
  have upper := card_le_card (union_subset (sub x hx) (sub y hy))
  have total := card_union_add_card_inter (B * {x}) (B * {y})
  rw [intersection, card_mul_singleton, card_mul_singleton] at total
  exact ⟨x * y⁻¹, fun eq => ne (mul_inv_eq_one.mp eq), by omega⟩

end ConductorDescent.Interval.Atom
