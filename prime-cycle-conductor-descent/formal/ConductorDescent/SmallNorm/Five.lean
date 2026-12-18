module

public import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.Twelve
import ConductorDescent.SmallNorm.Fifteen
import ConductorDescent.SmallNorm.Sixteen
import ConductorDescent.SmallNorm.Seventeen
import ConductorDescent.SmallNorm.Eighteen
import ConductorDescent.SmallNorm.Nineteen
import ConductorDescent.SmallNorm.Seven

/-!
# Nonvanishing from least prime five

Combining the small inventories with the norm-two obstruction
gives nonvanishing throughout the interval at least prime five
and above.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem five (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 19)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  rcases (show Fintype.card G ≤ 14 ∨ Fintype.card G = 15 ∨ Fintype.card G = 16 ∨
      Fintype.card G = 17 ∨ Fintype.card G = 18 ∨ Fintype.card G = 19 by omega) with
    h | h | h | h | h | h
  · exact five_through_14 ho least h pair
  · exact five_at_15 ho least h pair
  · exact five_at_16 ho least h pair
  · exact five_at_17 ho least h pair
  · exact five_at_18 ho least h pair
  exact five_at_19 ho least h pair

/-- A vanishing row in the interval requires a least prime below five. -/
theorem nonzero_from_five (hk : 1 < k) (least : p = k.minFac) (lo : 5 ≤ p)
    (size : Fintype.card G ≤ 4 * p - 1) (pair : (A, B) ∈ legendrePairs k G) :
    rowSum A ≠ 0 := by
  by_cases big : 7 ≤ p
  · exact nonzero_from_seven hk least big size pair
  have pp : p.Prime := by rw [least]; exact Nat.minFac_prime hk.ne'
  have h : p = 5 := by
    have ne : p ≠ 6 := fun eq => (by decide : ¬ Nat.Prime 6) (eq ▸ pp)
    omega
  have ho : Odd k := Nat.not_even_iff_odd.mp fun e => by
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (even_iff_two_dvd.mp e)
    omega
  exact five ho (h ▸ least) (by omega) pair

end ConductorDescent.SmallNorm
