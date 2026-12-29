module

public import Cyc22IntegralParameter

/-! The normalized Taylor rows, including the precise finite characteristic guard. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_live

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {U : Keys}

/-- Prepared polynomial row divided by its normalization factor. -/
@[expose] noncomputable def normalRow (u : IntegralDual U) (r : ℕ) (z : F) : F[X] :=
  C ((scale u r)⁻¹) * prepared u r z

theorem row_jet (u : IntegralDual U) {r : ℕ} (hr : r < U.card)
    (z : F) (j : ℕ) (hj : r + j < 11) :
    (normalRow u r z).coeff j = (r.factorial : F) / (r + j).factorial *
      (moment u r (r + j) / (u.D : F)) * z ^ (r + j) := by
  have e : (prepared u r z).coeff j =
      z ^ (r + j) * moment u r (r + j) / ((r + j).factorial : F) := by
    apply (eq_div_iff (factorial_live hj)).mpr
    rw [mul_comm, coefficient_exact u hr z j hj]
  rw [normalRow, coeff_C_mul, e, scale, inv_div]
  simp only [div_eq_mul_inv]
  ring

theorem row_origin (u : IntegralDual U) {r : ℕ} (hr : r < U.card) (z : F) :
    (normalRow u r z).coeff 0 = z ^ r := by
  have hn : r < 11 := by
    have hu := Finset.card_le_univ U
    rw [ZMod.card] at hu
    exact lt_of_lt_of_le hr hu
  rw [row_jet u hr z 0 (by omega), Nat.add_zero, moment_low u hr hr,
    ite_eq_left rfl, div_self (factorial_live hn), div_self u.unit, one_mul, one_mul]

theorem row_gap (u : IntegralDual U) {r j : ℕ} (hj : 0 < j)
    (h : r + j < U.card) (z : F) : (normalRow u r z).coeff j = 0 := by
  have hu := Finset.card_le_univ U
  rw [ZMod.card] at hu
  have hr : r < U.card := by omega
  rw [row_jet u hr z j (by omega), moment_low u hr h, ite_eq_right (by omega : r ≠ r + j),
    zero_div, mul_zero, zero_mul]

/-- Row rescaled and raised to a common height using the unit factor. -/
@[expose] noncomputable def adjust (u : IntegralDual U) (r height : ℕ) (P : F[X]) :
    F[X] := C (scale u r) * unitFactor ^ (height - r) * P

theorem adjust_row (u : IntegralDual U) {r height : ℕ} (hr : r < 11)
    (hh : r ≤ height) (z : F) (P : F[X]) :
    normalRow u r z * adjust u r height P =
      unitFactor ^ height * (atInt parameter (row u r z) * P) := by
  have e : C ((scale u r)⁻¹) * C (scale u r) = (1 : F[X]) := by
    rw [← map_mul, inv_mul_cancel₀ (scale_live u hr), map_one]
  rw [normalRow, prepared, adjust]
  calc
    _ = C ((scale u r)⁻¹) * C (scale u r) *
        (unitFactor ^ (height - r) * unitFactor ^ r) *
        (atInt parameter (row u r z) * P) := by ring
    _ = _ := by rw [e, one_mul, ← pow_add, Nat.sub_add_cancel hh]

theorem adjust_unit (u : IntegralDual U) {r : ℕ} (hr : r < 11)
    {P : F[X]} (hp : P.coeff 0 ≠ 0) : (adjust u r r P).coeff 0 ≠ 0 := by
  rw [adjust, Nat.sub_self, pow_zero, mul_one, coeff_C_mul]
  exact mul_ne_zero (scale_live u hr) hp

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
