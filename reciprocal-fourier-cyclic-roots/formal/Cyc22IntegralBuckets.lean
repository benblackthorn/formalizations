module

public import Cyc22IntegralWave

/-! Specialization commutes with ring maps; the eleven residue buckets agree through degree ten. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

theorem map_atInt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (t : R) (P : ℤ[X]) : f (atInt t P) = atInt (f t) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, map_add]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, atInt_C,
      variable_at, map_intCast]

theorem prime_binomial : (1 + X : F[X]) ^ 11 = 1 + X ^ 11 := by
  have h : (11 : F[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C : F →+* F[X]) (show (11 : F) = 0 by decide)
  calc
    _ = 1 + X ^ 11 + 11 * (X + 5 * X ^ 2 + 15 * X ^ 3 + 30 * X ^ 4 + 42 * X ^ 5 +
        42 * X ^ 6 + 30 * X ^ 7 + 15 * X ^ 8 + 5 * X ^ 9 + X ^ 10) := by ring
    _ = _ := by rw [h, zero_mul, add_zero]

private theorem full_cycles (k : ℕ) :
    (X : F[X]) ^ 11 ∣ (1 + X ^ 11) ^ k - 1 := by
  induction k with
  | zero => rw [pow_zero, sub_self]; exact dvd_zero _
  | succ k ih =>
    rw [pow_succ _ k, mul_add, mul_one, add_sub_right_comm]
    exact dvd_add ih (dvd_mul_left _ _)

theorem residue_power (n : ℕ) :
    (X : F[X]) ^ 11 ∣ (1 + X) ^ n - (1 + X) ^ (n : F).val := by
  rw [ZMod.val_natCast]
  have e : (1 + X : F[X]) ^ n =
      (1 + X) ^ (n % 11) * (1 + X ^ 11) ^ (n / 11) := by
    calc
      _ = (1 + X : F[X]) ^ (n % 11 + 11 * (n / 11)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, prime_binomial]
  rw [e, ← mul_sub_one]
  exact dvd_mul_of_dvd_right (full_cycles _) _

/-- Integer polynomial translated by minus one with an extra linear factor. -/
@[expose] noncomputable def translated (P : ℤ[X]) : ℤ[X] :=
  (X - 1) * atInt (X - 1 : ℤ[X]) P

theorem shift_value {R : Type} [CommRing R] (t : R) (P : ℤ[X]) :
    atInt t (translated P) = (t - 1) * atInt (t - 1) P := by
  rw [translated, map_mul, map_atInt, map_sub, variable_at, map_one]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
