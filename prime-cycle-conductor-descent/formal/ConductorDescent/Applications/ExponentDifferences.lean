module

public import ConductorDescent.Applications.DigitMoments
import Mathlib.Algebra.Field.ZMod

/-!
# The pooled autocorrelation of the low digits

A corrected lag gives a vanishing sum with exponents equal to the two lists of
directed differences and two zeros. Its second moment and the second moments of
the completed rows give the pooled autocorrelation modulo five.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Group G] [Fintype G]

private theorem difference_square_sum (u : G → ZMod 5) (h : ∑ x, u x ^ 2 = 0) (t : G) :
    ∑ x, (u x - u (x * t)) ^ 2 = -2 * ∑ x, u x * u (x * t) := by
  have ht : ∑ x, u (x * t) ^ 2 = 0 :=
    (Equiv.sum_comp (Equiv.mulRight t) fun x => u x ^ 2).trans h
  simp_rw [sub_sq, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, h,
    add_zero, zero_sub, neg_mul]

/-- Adding the order to form a nonnegative difference preserves its low digit. -/
theorem cast_difference {m : ℕ} (hm : 5 ∣ m) (x y : Fin m) :
    ((x.val + m - y.val : ℕ) : ZMod 5) = x.val - (y.val : ZMod 5) := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hm, add_zero]

private theorem pooled_difference_sum {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1)))
    {A B : G → ℂ} (e f : G → Fin (5 ^ (n + 1))) (he : ∀ x, A x = ζ ^ (e x).val)
    (hf : ∀ x, B x = ζ ^ (f x).val) {t : G}
    (ht : autocorrelation A t + autocorrelation B t = -2) :
    (∑ x, ((e x).val - ((e (x * t)).val : ZMod 5)) ^ 2) +
      (∑ x, ((f x).val - ((f (x * t)).val : ZMod 5)) ^ 2) = 0 := by
  have hm : 5 ∣ 5 ^ (n + 1) := dvd_pow_self _ (Nat.succ_ne_zero n)
  have hs := transfer_lag hζ e f he hf ht (fun k => (k : ZMod 5) ^ 2) (digit_square_sum hζ)
  simpa only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_add, cast_difference hm] using hs

/-- The exponent digits modulo five of a normalized pair over a power of five
have pooled autocorrelation zero at every lag, including the identity. -/
theorem pooled_digit_autocorrelation {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1)))
    {A B : G → ℂ} (h : (A, B) ∈ normalizedPairs (5 ^ (n + 1)) G)
    (e f : G → Fin (5 ^ (n + 1))) (he : ∀ x, A x = ζ ^ (e x).val)
    (hf : ∀ x, B x = ζ ^ (f x).val) (t : G) :
    (∑ x, (e x).val * ((e (x * t)).val : ZMod 5)) +
      (∑ x, (f x).val * ((f (x * t)).val : ZMod 5)) = 0 := by
  have ha := row_digit_square_sum hζ h.2.1 (fun x => (e x).val) he
  have hb := row_digit_square_sum hζ h.2.2 (fun x => (f x).val) hf
  by_cases ht : t = 1
  · subst t
    simp only [mul_one, ← sq, ha, hb, add_zero]
  have hd := pooled_difference_sum hζ e f he hf (h.1.2.2 t ht)
  rw [difference_square_sum _ ha, difference_square_sum _ hb, ← mul_add] at hd
  have hn : (-2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (mul_eq_zero.mp hd).resolve_left hn

end ConductorDescent
