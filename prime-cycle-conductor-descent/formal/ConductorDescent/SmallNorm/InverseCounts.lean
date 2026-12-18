module

public import ConductorDescent.SmallNorm.EdgeRatios
import Mathlib.Data.ZMod.Basic

/-!
# Inverting the shift and the label

An off-base label and its inverse have the same total multiplicity.
If they have the same multiplicity at every shift on an odd group,
then this total is even.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {c : ℂ}

theorem products_inverse (hk : 0 < k) (row : IsRow k A) (t : G) :
    powerCount m c (products t⁻¹ A) = powerCount m c⁻¹ (products t A) := by
  rw [products, products, powerCount_row, powerCount_row,
    ← Equiv.sum_comp (Equiv.mulRight t)]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right, star_eq_inv hk.ne' (row _)]
  simp only [← div_eq_mul_inv, ← inv_div (A x) (A (x * t)), inv_pow, inv_eq_iff_eq_inv]

theorem inverse_count (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (ne : c ≠ 1) (t : G) :
    powerCount m c (rowBag (correctedList A B t⁻¹)) =
      powerCount m c⁻¹ (rowBag (correctedList A B t)) := by
  rw [away_count ne, away_count (inv_ne_one.mpr ne), products_inverse hk hA,
    products_inverse hk hB]

private theorem products_id (hk : 0 < k) (row : IsRow k A) (ne : c ≠ 1) :
    powerCount m c (products 1 A) = 0 := by
  rw [products, powerCount_row]
  apply sum_eq_zero
  intro x _
  rw [mul_one, star_eq_inv hk.ne' (row _), mul_inv_cancel₀ (letter_ne_zero hk.ne' (row _)),
    one_pow, ite_eq_right ne.symm]

theorem away_identity (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B) (ne : c ≠ 1) :
    powerCount m c (rowBag (correctedList A B 1)) = 0 := by
  rw [away_count ne, products_id hk hA ne, products_id hk hB ne]

theorem even_inverse (odd : Odd (Fintype.card G)) (f : G → ℕ)
    (zero : f 1 = 0) (same : ∀ t, f t⁻¹ = f t) : 2 ∣ ∑ t, f t := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  apply sum_involution (fun t _ => t⁻¹)
  · intro t _
    rw [same, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro t _ nonzero eq
    have sq : t ^ 2 = 1 := by
      rw [pow_two]
      exact (congrArg (· * t) eq.symm).trans (inv_mul_cancel t)
    have id := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (Nat.coprime_two_left.mpr odd) (orderOf_dvd_of_pow_eq_one sq) orderOf_dvd_card)
    exact nonzero (by rw [id, zero, Nat.cast_zero])
  · exact fun t _ => inv_inv t
  exact fun t _ => mem_univ _

omit [Group G] in
/-- Congruences in individual fibers give the same congruence of totals. -/
theorem sum_residues (f g : G → ℕ) (point : ∀ t, f t % m = g t % m) :
    (∑ t, f t) % m = (∑ t, g t) % m := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_sum, Nat.cast_sum]
  exact sum_congr rfl fun t _ => (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (point t)

end ConductorDescent.SmallNorm
