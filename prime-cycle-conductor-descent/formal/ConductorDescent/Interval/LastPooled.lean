module

public import ConductorDescent.Interval.LastInventory

/-!
# One ratio ordinary in both rows

Of the seven labels, exclude one and the two orientations
of each frequent label. At least two labels remain. Their
total does not depend on the signs.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
variable {q r s i j k : ℕ} {d e : ℂ}

private theorem avoid (d e : ℂ) :
    ∃ z, IsLetter 7 z ∧ z ≠ 1 ∧ z ≠ d ∧ z ≠ d⁻¹ ∧ z ≠ e ∧ z ≠ e⁻¹ := by
  have nd : seven.Nodup := Multiset.Nodup.map
    (cycle_entry_injective (by decide : Nat.Prime 7) one_ne_zero) univ.nodup
  have size : seven.toFinset.card = 7 := by
    rw [Multiset.toFinset_card_of_nodup nd, seven, card_cycleBag]
  have small : ({1, d, d⁻¹, e, e⁻¹} : Finset ℂ).card < seven.toFinset.card := by
    have := card_insert_le (1 : ℂ) {d, d⁻¹, e, e⁻¹}
    have := card_insert_le d {d⁻¹, e, e⁻¹}
    have := card_insert_le d⁻¹ {e, e⁻¹}
    have := card_insert_le e {e⁻¹}
    have := card_singleton e⁻¹
    omega
  obtain ⟨z, hz, out⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨z, seven_letter (Multiset.mem_toFinset.mp hz), by simpa using out⟩

theorem totals24 (l : Profile A d q r s) (u : Profile B e i j k)
    (n : Fintype.card G = 24) : (∑ t ∈ off G, hits A B t 1) ≤ 332 := by
  have := l.agreements.1 n
  have := u.agreements.1 n
  rw [show (∑ t ∈ off G, hits A B t 1) = _ from sum_add_distrib]
  omega

theorem totals26 (l : Profile A d q r s) (u : Profile B e i j k)
    (n : Fintype.card G = 26) :
    344 ≤ (∑ t ∈ off G, hits A B t 1) ∧ (∑ t ∈ off G, hits A B t 1) ≤ 440 ∧
      ∃ z, IsLetter 7 z ∧ z ≠ 1 ∧ (∑ t ∈ off G, hits A B t z) = 152 := by
  have := l.agreements.2 n
  have := u.agreements.2 n
  obtain ⟨z, hz, ne, a, b, c, f⟩ := avoid d e
  have := l.ordinary n hz ne a b
  have := u.ordinary n hz ne c f
  simp only [hits, sum_add_distrib]
  exact ⟨by omega, by omega, z, hz, ne, by omega⟩

end ConductorDescent.Interval.Last
