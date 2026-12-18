module

public import ConductorDescent.Interval.AtomOverlap

/-!
# Few differences for the minimizing set at order 43

A nonidentity difference of a smallest minimizer occurs at most once.
When the other factor has size eleven, the budget of 110 nonidentity
differences precludes twenty distinct overlaps of size six.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [CommGroup G] [Fintype G] {B T : Finset G}

theorem Minimal.thin (m : Minimal B T) (n : Fintype.card G = 43) (b : B.card = 11) {d : G}
    (ne : d ≠ 1) : cuts T T d ≤ 1 := by
  have diff : T * {d} ≠ T * {1} := by
    intro eq
    have h := m.period_dvd ne eq univ
    have all : T * univ = univ := by
      obtain ⟨w, hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) m.admissible.1)
      exact eq_univ_of_forall fun z => mem_mul.mpr ⟨w, hw, w⁻¹ * z, mem_univ _,
        mul_inv_cancel_left _ _⟩
    rw [all, card_univ, n] at h
    have := (Nat.dvd_prime (by decide : Nat.Prime 43)).mp h
    have := m.admissible.1
    have := m.outside
    have := card_le_card_mul_right (s := T) (card_pos.mp (by omega : 0 < B.card))
    omega
  simpa only [intersection, inv_one, mul_one] using m.sparse _ _ diff

private theorem mass (B : Finset G) :
    ∑ d ∈ univ.erase (1 : G), cuts B B d = B.card * B.card - B.card := by
  have eq := sum_erase_add _ (cuts B B) (mem_univ (1 : G))
  have one := cross_add_overlap B (1 : G)
  rw [cross_one] at one
  rw [cuts_sum] at eq
  omega

theorem at_most_four (m : Minimal B T) (n : Fintype.card G = 43) (b : B.card = 11)
    (lower : ∀ d, d ≠ 1 → 0 < cuts T T d → 6 ≤ cuts B B d) : T.card ≤ 4 := by
  have sum (d) (hd : d ∈ univ.erase (1 : G)) : 6 * cuts T T d ≤ cuts B B d := by
    have ne := (mem_erase.mp hd).1
    have := m.thin n b ne
    have := lower d ne
    omega
  have total := sum_le_sum sum
  rw [← mul_sum, mass, mass, b] at total
  by_contra! low
  have excess := Nat.mul_le_mul (show 5 ≤ T.card from low) (show 4 ≤ T.card - 1 by omega)
  rw [Nat.mul_sub, Nat.mul_one] at excess
  omega

end ConductorDescent.Interval.Atom
