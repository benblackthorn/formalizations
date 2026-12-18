module

public import ConductorDescent.Applications.VanishingDigits
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pascal coefficients at a power of three

Lucas's formula gives both the vanishing range of a ternary
cycle and enough coefficients to recover every letter.
-/

public section

namespace ConductorDescent.FortyFour

/-- The coefficient of degree `k` in `(1 + X)^a` modulo three. -/
@[expose]
def pascal (k a : ℕ) : ZMod 3 := a.choose k

private theorem lucas (k a : ℕ) : pascal k a =
    pascal (k%3) (a%3) * pascal (k/3) (a/3) := by
  unfold pascal
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem shift (k a n t : ℕ) :
    pascal k (a + 3^(n+1)*t) = pascal (k%3) (a%3) * pascal (k/3) (a/3 + 3^n*t) := by
  rw [lucas, pow_succ', mul_assoc, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide : 0 < 3)]

private theorem periodic (n k a t : ℕ) (hk : k < 3^n) :
    pascal k (a + 3^n*t) = pascal k a := by
  induction n generalizing k a with
  | zero =>
    have : k = 0 := by rw [pow_zero] at hk; omega
    simp [this, pascal]
  | succ n ih =>
    rw [shift, ih (k/3) (a/3) (by rw [pow_succ] at hk; omega), ← lucas]

private theorem cycle (n k a : ℕ) (hk : k < 2*3^n) :
    ∑ t : Fin 3, pascal k (a + 3^n*t.val) = 0 := by
  induction n generalizing k a with
  | zero =>
    rw [pow_zero] at hk
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · simp [pascal]
      decide
    simp only [Fin.sum_univ_three, pascal, Nat.choose_one_right, pow_zero, one_mul,
      Nat.cast_add]
    exact (by decide : ∀ x : ZMod 3, (x+0)+(x+1)+(x+2) = 0) a
  | succ n ih =>
    simp only [shift, ← Finset.mul_sum, ih (k/3) (a/3) (by rw [pow_succ] at hk; omega),
      mul_zero]

theorem mod_pascal {n k : ℕ} (x : ℕ) (h : k < 3^n) :
    pascal k x = pascal k (x % 3^n) := by
  have eq := periodic n k (x % 3^n) (x / 3^n) h
  rwa [Nat.mod_add_div] at eq

theorem all_moments {ζ : ℂ} {n k : ℕ}
    (hζ : IsPrimitiveRoot ζ (3 ^ (n+1))) (hk : k < 2 * 3^n)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (hz : ∑ i, ζ ^ e i = 0) :
    ∑ i, pascal k (e i) = 0 := by
  apply transfer_prime_power Nat.prime_three hζ _ _ (fun a _ => cycle n k a hk) e hz
  intro a
  have h := periodic (n+1) k (a % 3^(n+1)) (a / 3^(n+1)) (by rw [pow_succ]; omega)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem letters_equal {n a b : ℕ} (ha : a < 3^(n+1)) (hb : b < 3^(n+1))
    (h : ∀ k ≤ 3^n, pascal k a = pascal k b) : a = b := by
  have e : a % 3 = b % 3 := by
    have hh := h 1 (Nat.one_le_pow _ _ (by decide))
    simp only [pascal, Nat.choose_one_right, ZMod.natCast_eq_natCast_iff] at hh
    exact hh
  induction n generalizing a b with
  | zero =>
    rw [pow_one] at ha hb
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  | succ n ih =>
    have all (k : ℕ) (hk : k ≤ 3^n) : pascal k (a/3) = pascal k (b/3) := by
      have hh := h (k*3) (by rw [pow_succ]; omega)
      rw [lucas, lucas _ b] at hh
      simpa [pascal] using hh
    rw [pow_succ _ (n+1)] at ha hb
    have eq := ih (a := a/3) (b := b/3) (by omega) (by omega) all (by
      have low := all 1 (Nat.one_le_pow _ _ (by decide))
      simp only [pascal, Nat.choose_one_right, ZMod.natCast_eq_natCast_iff] at low
      exact low)
    omega

end ConductorDescent.FortyFour
