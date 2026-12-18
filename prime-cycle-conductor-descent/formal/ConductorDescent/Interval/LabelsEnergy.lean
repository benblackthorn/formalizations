module

public import ConductorDescent.Interval.LabelsWithin
public import ConductorDescent.Interval.FibreCuts
import Mathlib.Algebra.Order.Chebyshev

/-!
# Projected populations of the four slots

The identity lag and the kernel lags express a sum of squares of
the projected populations. A whole full slot above a single point
raises the lower bound by a multiple of the square of the prime.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {H : Type v} [Group H] [Fintype H]
  (π : G →* H) (A : Slots p (Fin 3) G)

/-- The sum of the squares of the populations of a single slot. -/
@[expose]
noncomputable def energy (S : Finset G) : ℕ := ∑ y, population π S y ^ 2

/-- The four slots' total contribution. -/
@[expose]
noncomputable def squares : ℕ := ∑ i, energy π (A.sites i)

theorem kernel :
    (∑ t with π t = 1, within A t) = squares π A := by
  simp only [within]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simpa only [mul_one, ← sq, energy] using fibre_cuts π (A.sites i) (A.sites i) 1

theorem one : within A 1 = Fintype.card G := by
  have count := sum_fiberwise univ A.slot (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ] at count
  have eq (i) : cuts (A.sites i) (A.sites i) 1 = (A.sites i).card := by
    simpa only [cross_one, zero_add] using cross_add_overlap (A.sites i) 1
  simp only [within, eq]
  rw [← count]
  apply sum_congr rfl
  intro i _
  apply congrArg Finset.card
  ext j
  simp [Slots.mem_sites]

omit [Fintype G] in
private theorem lower (S : Finset G) : S.card ^ 2 ≤ Fintype.card H * energy π S := by
  simpa only [sum_population, card_univ, Nat.cast_id, energy] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := population π S)

theorem minimum (hp : 0 < p) :
    (p - 1) ^ 2 + 3 * p ^ 2 ≤ Fintype.card H * squares π A := by
  have cap (i : Option (Fin 3)) :
      (if i = none then (p - 1) ^ 2 else p ^ 2) ≤ Fintype.card H * energy π (A.sites i) := by
    refine le_trans ?_ (lower π _)
    have e := A.card_sites hp i
    split_ifs at e ⊢
    · rw [show (A.sites i).card = p - 1 by omega]
    rw [show (A.sites i).card = p by omega]
  have total := sum_le_sum (s := univ) (fun i _ => cap i)
  rw [← mul_sum, Fintype.sum_option] at total
  simpa [squares] using total

theorem concentrated (hp : 0 < p) (i : Fin 3) {y : H}
    (at_y : population π (A.sites (some i)) y = p) :
    (p - 1) ^ 2 + (Fintype.card H * p ^ 2 + 2 * p ^ 2) ≤ Fintype.card H * squares π A := by
  have mark := lower π (A.sites none)
  have size := A.card_sites hp none
  rw [show (A.sites none).card = p - 1 by simp at size; omega] at mark
  have full : p ^ 2 ≤ energy π (A.sites (some i)) := by
    conv_lhs => rw [← at_y]
    exact single_le_sum (f := fun z => population π (A.sites (some i)) z ^ 2)
      (fun _ _ => Nat.zero_le _) (mem_univ y)
  have rest (j : Fin 3) : p ^ 2 ≤ Fintype.card H * energy π (A.sites (some j)) := by
    have l := lower π (A.sites (some j))
    rwa [show (A.sites (some j)).card = p by simpa using A.card_sites hp (some j)] at l
  have total := sum_le_sum (s := univ.erase i) (fun j _ => rest j)
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_sum] at total
  rw [squares, Fintype.sum_option, ← add_sum_erase _ _ (mem_univ i), mul_add, mul_add]
  exact Nat.add_le_add mark (Nat.add_le_add (Nat.mul_le_mul_left _ full) total)

end ConductorDescent.Interval.Labels
