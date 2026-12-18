module

public import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Parameters
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.SmallNorm.PrimeStep
import ConductorDescent.SmallNorm.RelativePowers
import ConductorDescent.SmallNorm.SliceEnergy
import ConductorDescent.SmallNorm.SmallAlphabet

/-!
# The two small alphabets

At a single prime the variance identity implies that two is a square modulo
that prime. This rules out both three and five. At seven the coefficient of
the three exceptional terms is a signed letter. Complementation absorbs
the sign, leaving either three or four seventh roots.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k r : ℕ} {z : ℂ}

private theorem nonsquare (small : r = 3 ∨ r = 5) (a b : ℤ)
    (eq : (r : ℤ) * a = 2 * ((r - 1 : ℕ) : ℤ) + b * b) : False := by
  rcases small with rfl | rfl
  · norm_num at eq
    have h : b * b % 3 = 2 := by omega
    rw [Int.mul_emod] at h
    have lo := Int.emod_nonneg b (by decide : (3 : ℤ) ≠ 0)
    have hi := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 3)
    interval_cases b % 3 <;> norm_num at h
  norm_num at eq
  have h : b * b % 5 = 2 := by omega
  rw [Int.mul_emod] at h
  have lo := Int.emod_nonneg b (by decide : (5 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 5)
  interval_cases b % 5 <;> norm_num at h

private theorem prime_obstruction (small : r = 3 ∨ r = 5)
    (hz : z ∈ AddSubgroup.closure (roots r)) (two : z * star z = 2) : False := by
  have hr : r.Prime := by rcases small with rfl | rfl <;> decide
  obtain ⟨c, hc, _, powers⟩ := simple_powers hr (by decide : 0 < 1) (Nat.coprime_one_right _)
    (by simpa only [mul_one] using hz : z ∈ AddSubgroup.closure (roots (r * 1))) two
  choose v hv using fun i => integer_sum (hc i)
  have total := simple_energy hr.pos (root_primitive r hr.ne_zero) powers
  rw [coefficient_variance, wave] at total
  simp only [hv, one_pow, mul_one, star_sum, star_intCast, Nat.cast_mul, Nat.cast_ofNat] at total
  apply nonsquare small (∑ i, v i * v i) (∑ i, v i)
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_add, Int.cast_ofNat]
  linear_combination total / 2

private theorem fifteen (dv : k ∣ 15) (hz : z ∈ AddSubgroup.closure (roots k))
    (two : z * star z = 2) : k = 15 := by
  have small : ∀ i : Fin 16, i.val ∣ 15 → i.val ∣ 3 ∨ i.val ∣ 5 ∨ i.val = 15 := by decide
  have lt : k < 16 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dv)
  rcases small ⟨k, lt⟩ dv with three | five | exact_order
  · have sub : roots k ⊆ roots 3 := fun _ h => letter_of_dvd three h
    exact (prime_obstruction (.inl rfl) (AddSubgroup.closure_mono sub hz) two).elim
  · have sub : roots k ⊆ roots 5 := fun _ h => letter_of_dvd five h
    exact (prime_obstruction (.inr rfl) (AddSubgroup.closure_mono sub hz) two).elim
  exact exact_order

/-- Complementation negates the sum of a subset of the seventh roots. -/
theorem seventh_complement (S : Finset (Fin 7)) :
    (∑ j ∈ Sᶜ, root 7 ^ j.val) = -(∑ j ∈ S, root 7 ^ j.val) := by
  apply eq_neg_of_add_eq_zero_right
  rw [sum_add_sum_compl, Fin.sum_univ_eq_sum_range]
  exact (root_primitive 7 (by decide)).geom_sum_eq_zero (by decide)

/-- In an odd alphabet an integral sum of squared modulus two is, up to an
allowed phase, a seventh-root triple or its complement, or an integral sum
of fifteenth roots. The corresponding order divides the alphabet order. -/
theorem norm_two (ho : Odd k) (hz : z ∈ AddSubgroup.closure (roots k))
    (two : z * star z = 2) :
    (7 ∣ k ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7), S.card = 3 ∧
      (z = a * ∑ j ∈ S, root 7 ^ j.val ∨ z = a * ∑ j ∈ Sᶜ, root 7 ^ j.val)) ∨
    (15 ∣ k ∧ ∃ a ∈ roots k, ∃ b ∈ AddSubgroup.closure (roots 15), z = a * b) := by
  obtain ⟨n, _, small, nk, a, ha, b, hb, form, nb⟩ := reduce_alphabet ho hz two
  by_cases sd : 7 ∣ n
  swap
  · have cop := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr sd).symm
    have nd : n ∣ 15 := cop.dvd_of_dvd_mul_left small
    obtain rfl := fifteen nd hb nb
    exact .inr ⟨nk, a, ha, b, hb, form⟩
  obtain ⟨m, rfl⟩ := sd
  have md := (Nat.dvd_mul_left m 7).trans nk
  have mo := ho.of_dvd_nat md
  rcases prime_step (by decide : Nat.Prime 7) (by decide) mo.pos (.inr le_rfl) hb nb with
    ⟨e, he, w, hw, ew, nw⟩ | ⟨_, S, size, d, hd, unit, sum⟩
  · have dv : m ∣ 15 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp small
    obtain rfl := fifteen dv hw nw
    exact .inr ⟨md, a * e, Interval.root_mul ha (letter_of_dvd nk he), w, hw,
      by rw [form, ew, mul_assoc]⟩
  have seven := (Nat.dvd_mul_right 7 m).trans nk
  left
  refine ⟨seven, ?_⟩
  rcases signed_root mo hd unit with pos | neg
  · exact ⟨a * d, Interval.root_mul ha (letter_of_dvd md pos), S, size,
      .inl (by rw [form, sum, mul_assoc])⟩
  exact ⟨a * -d, Interval.root_mul ha (letter_of_dvd md neg), S, size,
    .inr (by rw [form, sum, seventh_complement, mul_assoc, neg_mul_neg])⟩

end ConductorDescent.SmallNorm
