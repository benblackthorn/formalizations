module

import ConductorDescent.SmallNorm.ForcedCycle
public import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.SmallNorm.PowerPartition
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.BlockLabels

/-!
# A seven-cycle next to three seventh roots

In order ten the forced cycle makes the trace of a root equal to a
third. Nine copies of that integral sum would have total squared
modulus one, contradicting the support bound.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem third (hk : 0 < k) {z : ℂ} (hz : z ∈ roots k)
    (eq : 3 * (z + star z) = 1) : False := by
  have mem : z + star z ∈ AddSubgroup.closure (roots k) :=
    add_mem (AddSubgroup.subset_closure hz) (AddSubgroup.subset_closure
      (show (star z) ^ k = 1 by rw [← star_pow, hz, star_one]))
  have ne : z + star z ≠ 0 := fun h => by rw [h] at eq; norm_num at eq
  have cap := support_bound hk (fun _ : Fin 9 => z + star z) (fun _ => mem) (n := 1) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, star_add, star_star]
    push_cast
    linear_combination (3 * (z + star z) + 1) * eq)
  rw [filter_true_of_mem (fun _ _ => ne), card_univ, Fintype.card_fin] at cap
  omega

/-- The order-ten partition of the companion cannot occur. -/
theorem exclude_ten (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (first : Cycles k (rowBag A))
    {S : Finset (Fin 7)} {b : ℂ} (hb : b ∈ roots k)
    (eq : rowBag B = seventhBag S + cycleBag 7 b) : False := by
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card, card_cycleBag] at len
  have prime : Nat.Prime 7 := by decide
  have energy := forced_energy ho.pos pair (five_lags ho least (by omega) pair) prime
    ⟨b ^ 7, .inr (by rw [eq, powerCount_add, powerCount_cycle prime]; omega)⟩
    (by rw [← least, size]; decide)
    (fun Y cy h => by
      obtain ⟨i, hi⟩ := cy.odd_of_short ho (by omega) (by omega)
      omega)
  have vanish := retained prime first (fun Y cy h => by
    rw [card_rowBag] at h
    exact no_short_cycles cy (by omega) (by omega))
  dsimp only at energy
  rw [← row_power, vanish, zero_mul, zero_add, ← row_power B, eq, Multiset.map_add,
    Multiset.sum_add, collapse prime, seventh_repeat (dvd_refl 7), Multiset.sum_replicate,
    show S.card = 3 by omega, size, nsmul_eq_mul, star_add, star_mul', star_mul', star_one,
    star_natCast, star_natCast] at energy
  norm_num only [Nat.cast_ofNat] at energy
  apply third ho.pos (letter_pow (j := 7) hb)
  linear_combination energy / 7 - 7 * unit_power ho.pos hb 7

end ConductorDescent.SmallNorm
