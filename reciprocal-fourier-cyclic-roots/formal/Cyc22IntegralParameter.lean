module

public import Cyc22IntegralExponent

/-! Compare the undivided exponential to the integer quotient at the earlier precision. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Truncated reciprocal-factorial series with its constant term removed. -/
@[expose] noncomputable def parameter : F[X] := series - 1

theorem parameter_divisible : X ∣ parameter := by
  have h : (X : F[X]) ^ 1 ∣ parameter := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have e : n = 0 := by omega
    simp [parameter, e, series_unit]
  rwa [pow_one] at h

/-- Chosen factor after dividing the parameter by the polynomial variable. -/
@[expose] noncomputable def unitFactor : F[X] := Classical.choose parameter_divisible

theorem parameter_factor : parameter = X * unitFactor :=
  Classical.choose_spec parameter_divisible

theorem unitFactor_zero : unitFactor.coeff 0 = 1 := by
  have h := congrArg (fun P : F[X] => P.coeff 1) parameter_factor
  change parameter.coeff 1 = (X * unitFactor).coeff 1 at h
  have e : (X * unitFactor).coeff 1 = unitFactor.coeff 0 := by
    simpa only [pow_one, Nat.zero_add] using move_degree unitFactor 1 0
  rw [e, parameter, coeff_sub, series_coeff (by decide : 1 < 11)] at h
  simpa only [Polynomial.coeff_one,ite_false,one_ne_zero,sub_zero,
    Nat.factorial_one,Nat.cast_one,inv_one] using h.symm

variable {U : Keys}

/-- Dual row evaluated at the parameter with the compensating unit power. -/
@[expose] noncomputable def prepared (u : IntegralDual U) (r : ℕ) (z : F) : F[X] :=
  unitFactor ^ r * atInt parameter (row u r z)

theorem before_division (u : IntegralDual U) {r : ℕ} (hr : r < U.card) (z : F) :
    X ^ r * prepared u r z =
      ∑ x ∈ U, C (u.mu r x : F) * series ^ (x.val * z.val) := by
  rw [prepared, ← mul_assoc, ← mul_pow, ← parameter_factor]
  have e := congrArg (atInt parameter) (row_eq u hr z)
  rw [map_mul, map_pow, variable_at] at e
  rw [← e, raw, map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, atInt_C, kernel, map_pow, map_add, map_one, variable_at,
    show 1 + parameter = series by unfold parameter; ring, map_intCast]

/-- Field moment of the dual weights at a specified row order. -/
@[expose] def moment (u : IntegralDual U) (r n : ℕ) : F :=
  ∑ x ∈ U, (u.mu r x : F) * x ^ n

theorem moment_low (u : IntegralDual U) {r n : ℕ} (hr : r < U.card) (hn : n < U.card) :
    moment u r n = if r = n then (u.D : F) else 0 := by
  have e := congrArg (fun a : ℤ => (a : F)) (u.low r hr n hn)
  simpa only [moment, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    ZMod.natCast_zmod_val, apply_ite, Int.cast_zero] using e

theorem coefficient_exact (u : IntegralDual U) {r : ℕ} (hr : r < U.card)
    (z : F) (j : ℕ) (hj : r + j < 11) :
    ((r + j).factorial : F) * (prepared u r z).coeff j =
      z ^ (r + j) * moment u r (r + j) := by
  rw [← move_degree (prepared u r z) r j, before_division u hr,
    Nat.add_comm j r, sum_coeff, moment, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [coeff_C_mul, mul_left_comm, factorial_power _ _ hj,
    Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_pow]
  ring

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
