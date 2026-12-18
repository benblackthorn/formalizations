module

public import ConductorDescent.Applications.VanishingDigits
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The first two digits in a prime-power vanishing sum

For an odd prime p, substitute 1 + T for a primitive root of order pᵃ
with a ≥ 2. The first 2p coefficients vanish modulo p. Lucas's formula
makes each coefficient in this range affine in the second digit.
-/

public section

namespace ConductorDescent.FortyFour

variable {p n k : ℕ}

theorem choose_digit (hp : p.Prime) (x : ℕ) (hk : k < p) :
    (x.choose k : ZMod p) = ((x % p).choose k : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := x) (k := k))
  simpa only [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.choose_zero_right, mul_one] using h

private theorem expand (hp : p.Prime) (x d : ℕ) (hk : k < 2 * p) :
    ((x + p * d).choose k : ZMod p) =
      (x.choose k : ZMod p) +
        (if k / p = 1 then ((x % p).choose (k % p) : ZMod p) else 0) * d := by
  let : Fact p.Prime := ⟨hp⟩
  have cast (a : ℕ) := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := k))
  rw [cast (x + p * d), cast x, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos]
  have h := (Nat.div_lt_iff_lt_mul hp.pos).mpr hk
  have cases (d : ℕ) (hd : d < 2) : d = 0 ∨ d = 1 := by omega
  rcases cases _ h with e | e
  · simp [e]
  · simp [e, Nat.choose_one_right, mul_add]

theorem choose_order (hp : p.Prime) (hk : k < 2 * p) (pos : 0 < k) :
    ((p ^ (n+2)).choose k : ZMod p) = 0 := by
  have e := expand hp 0 (p ^ (n+1)) hk
  simpa only [zero_add, ← pow_succ' p (n+1), Nat.choose_eq_zero_of_lt pos, Nat.cast_zero,
    Nat.cast_pow, ZMod.natCast_self, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero] using e

private theorem digit_sum (hp : p.Prime) (h : 3 ≤ p) :
    ∑ j : Fin p, (j.val : ZMod p) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ZMod p)), ← Nat.cast_sum]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  have d : p ∣ (∑ i ∈ Finset.range p, i) * 2 := by
    rw [Finset.sum_range_id_mul_two]
    exact dvd_mul_right _ _
  exact (hp.dvd_mul.mp d).resolve_right fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

theorem zero_moments (hp : p.Prime) (lo : 3 ≤ p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) (hk : k < 2 * p)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (hz : ∑ i, ζ ^ e i = 0) :
    ∑ i, ((e i).choose k : ZMod p) = 0 := by
  refine transfer_prime_power (n := n + 1) hp hζ
    (fun x => (x.choose k : ZMod p)) ?_ ?_ e hz
  · intro x
    let q := p ^ (n + 2)
    change ((x % q).choose k : ZMod p) = (x.choose k : ZMod p)
    have step := expand hp (x % q) (p ^ (n + 1) * (x / q)) hk
    rw [← mul_assoc, ← pow_succ', Nat.mod_add_div, Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_self, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero, add_zero] at step
    exact step.symm
  intro r _
  simp only [pow_succ' p n, mul_assoc, expand hp _ _ hk, Nat.cast_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul, zero_add]
  rw [← Finset.mul_sum, ← Finset.mul_sum, digit_sum hp lo, mul_zero, mul_zero]

end ConductorDescent.FortyFour
