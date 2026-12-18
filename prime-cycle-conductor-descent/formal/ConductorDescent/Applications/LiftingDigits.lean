module

public import ConductorDescent.Applications.ExponentDifferences
import ConductorDescent.Boundary.Roots
import Mathlib.Data.ZMod.Basic

/-!
# Removing a compatible lift of the low digits

For a power of five of order at least twenty-five the vanishing equations
remain valid after reweighting by any function of the exponent modulo five.
Choose a signed lift which respects all differences occurring in either row.
Its inverse phase then removes one power of five from the alphabet.
-/

public section

namespace ConductorDescent

variable {n : ℕ} {ζ : ℂ}

/-- Weighting each term by a function of its low digit preserves vanishing. -/
theorem weighted_low_digits (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2)))
    (c : ZMod 5 → ℂ) {ι : Type*} [Fintype ι] (e : ι → ℕ) (hz : ∑ x, ζ ^ e x = 0) :
    ∑ x, c (e x) * ζ ^ e x = 0 := by
  refine transfer_prime_power Nat.prime_five hζ (fun k => c k * ζ ^ k) ?_ ?_ e hz
  · intro j
    rw [residue_period (dvd_pow_self _ (Nat.succ_ne_zero (n + 1))),
      ← pow_eq_pow_mod _ hζ.pow_eq_one]
  · intro r _
    have hm : 5 ∣ 5 ^ (n + 1) := dvd_pow_self _ (Nat.succ_ne_zero n)
    have hω := hζ.pow (pow_pos (by decide) _) (pow_succ 5 (n + 1))
    simp only [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hm, zero_mul,
      add_zero, pow_add ζ, pow_mul ζ]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => (ζ ^ 5 ^ (n + 1)) ^ j),
      hω.geom_sum_eq_zero (by decide), mul_zero, mul_zero]

private theorem remove_power (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2)))
    {r : ZMod 5 → ℤ} (hr : ∀ d, (r d : ZMod 5) = d) (j : ℕ) :
    ζ ^ (-r j) * ζ ^ j ∈ roots (5 ^ (n + 1)) := by
  have h : ((-r j + (j : ℤ) : ℤ) : ZMod 5) = 0 := by
    rw [Int.cast_add, Int.cast_neg, hr, Int.cast_natCast, neg_add_cancel]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have hn : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ (by decide))
  change (ζ ^ (-r j) * ζ ^ j) ^ 5 ^ (n + 1) = 1
  rw [← zpow_natCast ζ j, ← zpow_add₀ hn, hk, ← zpow_natCast, ← zpow_mul]
  rw [show (5 : ℕ) * k * ((5 ^ (n + 1) : ℕ) : ℤ) = ((5 ^ (n + 2) : ℕ) : ℤ) * k by
    rw [pow_succ 5 (n + 1), Nat.cast_mul, mul_comm _ ((5 ^ (n + 1) : ℕ) : ℤ),
      ← mul_assoc], zpow_mul, hζ.zpow_eq_one, one_zpow]

variable {G : Type*}

private theorem weighted_row [Fintype G] (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2)))
    {A : G → ℂ} (hs : rowSum A = -1) (e : G → ℕ) (he : ∀ x, A x = ζ ^ e x)
    (c : ZMod 5 → ℂ) (hc : c 0 = 1) :
    rowSum (fun x => c (e x) * ζ ^ e x) = -1 := by
  have h := transfer_row hs e he (fun j => c j * ζ ^ j) (weighted_low_digits hζ c)
  rw [Nat.cast_zero, hc, pow_zero, mul_one] at h
  exact eq_neg_of_add_eq_zero_right h

/-- On a given word, each directed difference can be lifted by subtracting
the integer representatives of its two endpoints. -/
@[expose]
def RespectsDifferences (r : ZMod 5 → ℤ) (u : G → ZMod 5) : Prop :=
  ∀ x y, r (u x - u y) = r (u x) - r (u y)

private theorem weighted_product (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2)))
    (e : G → Fin (5 ^ (n + 2))) {r : ZMod 5 → ℤ}
    (hr : RespectsDifferences r (fun x => (e x).val)) (x y : G) :
    ζ ^ (-r ((e x).val + 5 ^ (n + 2) - (e y).val : ℕ)) *
      ζ ^ ((e x).val + 5 ^ (n + 2) - (e y).val) =
    ζ ^ (-r (e x).val) * ζ ^ (e x).val * star (ζ ^ (-r (e y).val) * ζ ^ (e y).val) := by
  have hn : 5 ^ (n + 2) ≠ 0 := pow_ne_zero _ (by decide)
  have hm : 5 ∣ 5 ^ (n + 2) := dvd_pow_self _ (Nat.succ_ne_zero (n + 1))
  rw [cast_difference hm, power_difference hζ, hr, neg_sub, ← neg_sub_neg,
    zpow_sub₀ (hζ.ne_zero hn), div_eq_mul_inv, star_mul', star_zpow₀,
    Boundary.star_eq_inv hn hζ.pow_eq_one, inv_zpow]
  exact mul_mul_mul_comm _ _ _ _

/-- A common lift respecting the differences in each row gives a normalized
pair over the next smaller power. Its rows need not be the original rows. -/
theorem remove_low_digit [Fintype G] [Group G] (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2))) {A B : G → ℂ}
    (h : (A, B) ∈ normalizedPairs (5 ^ (n + 2)) G)
    (e f : G → Fin (5 ^ (n + 2))) (he : ∀ x, A x = ζ ^ (e x).val)
    (hf : ∀ x, B x = ζ ^ (f x).val) {r : ZMod 5 → ℤ}
    (hroot : ∀ d, (r d : ZMod 5) = d) (hzero : r 0 = 0)
    (h₁ : RespectsDifferences r (fun x => (e x).val))
    (h₂ : RespectsDifferences r (fun x => (f x).val)) :
    (fun x => ζ ^ (-r (e x).val) * ζ ^ (e x).val,
     fun x => ζ ^ (-r (f x).val) * ζ ^ (f x).val) ∈ normalizedPairs (5 ^ (n + 1)) G := by
  let c (d : ZMod 5) := ζ ^ (-r d)
  have h0 : c 0 = 1 := by rw [show c 0 = ζ ^ (-r 0) from rfl, hzero, neg_zero, zpow_zero]
  refine ⟨⟨fun _ => remove_power hζ hroot _, fun _ => remove_power hζ hroot _, ?_⟩,
    weighted_row hζ h.2.1 _ he c h0, weighted_row hζ h.2.2 _ hf c h0⟩
  intro t ht
  have hl := transfer_lag hζ e f he hf (h.1.2.2 t ht)
    (fun k => c k * ζ ^ k) (weighted_low_digits hζ c)
  rw [Nat.cast_zero, h0, pow_zero, mul_one, add_add_add_comm, one_add_one_eq_two] at hl
  unfold c at hl
  simp_rw [weighted_product hζ e h₁, weighted_product hζ f h₂] at hl
  exact eq_neg_of_add_eq_zero_right hl

end ConductorDescent
