module

public import ConductorDescent.Interval.AtomPeriod
import Mathlib.Tactic.IntervalCases

/-!
# The possible periodic sizes

At the three small time orders the size of a periodic minimizer
would divide both the group order and the product-set size. The
expansion and lower bounds make this impossible, including at 51.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {p : ℕ} {G : Type u} [CommGroup G] [Fintype G] {B T : Finset G}

theorem orders (pp : p.Prime) (lo : 11 ≤ p) (hi : p ≤ 17) :
    p = 11 ∨ p = 13 ∨ p = 17 := by
  interval_cases p <;> first | exact False.elim (by revert pp; decide) | simp

private theorem sizes {t c : ℕ} (pp : p.Prime) (lo : 11 ≤ p) (hi : p ≤ 17)
    (dt : t ∣ 4 * p - 1) (dc : t ∣ c)
    (low : 3 * p < 2 * c) (bound : c ≤ t + p) (top : t + c ≤ 4 * p - 1) : False := by
  rcases orders pp lo hi with rfl | rfl | rfl
  · have := (Nat.dvd_prime (by decide : Nat.Prime (4 * 11 - 1))).mp dt
    omega
  · have e : t = 17 := by
      obtain ⟨u, eq⟩ := dt
      have small : u < 8 := by
        by_contra! h
        have := Nat.mul_le_mul (by omega : 7 ≤ t) h
        omega
      interval_cases u <;> omega
    rw [e] at dc
    omega
  have := (Nat.dvd_prime (by decide : Nat.Prime (4 * 17 - 1))).mp dt
  omega

theorem Minimal.distinct (m : Minimal B T) (pp : p.Prime) (lo : 11 ≤ p) (hi : p ≤ 17)
    (n : Fintype.card G = 4 * p - 1)
    (low : 3 * p < 2 * (T * B).card) (bound : (T * B).card ≤ T.card + p)
    {x y : G} (ne : x ≠ y) : T * {x} ≠ T * {y} := by
  intro eq
  have all : T * univ = univ := by
    obtain ⟨w, hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) m.admissible.1)
    exact eq_univ_of_forall fun z => mem_mul.mpr ⟨w, hw, w⁻¹ * z, mem_univ _,
      mul_inv_cancel_left _ _⟩
  have dt := m.period_dvd ne eq univ
  rw [all, card_univ, n] at dt
  exact sizes pp lo hi dt (m.period_dvd ne eq B) low bound (n ▸ m.outside)

end ConductorDescent.Interval.Atom
