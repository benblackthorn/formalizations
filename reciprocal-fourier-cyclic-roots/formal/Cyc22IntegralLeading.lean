module

public import Cyc22IntegralFourPoints

/-! Leading factors of the integer rows. Zero frequency is not divided by. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_live

theorem at_zero (P : ℤ[X]) : atInt (0 : F) P = (P.coeff 0 : F) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add, hp, hq, coeff_add, Int.cast_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, atInt_C, variable_at]
    cases n <;> simp

variable {U : Keys}

/-- Dual integer normalization divided by the factorial of the row order. -/
@[expose] def scale (u : IntegralDual U) (r : ℕ) : F :=
  (u.D : F) / (r.factorial : F)

theorem scale_live (u : IntegralDual U) {r : ℕ} (hr : r < 11) :
    scale u r ≠ 0 := div_ne_zero u.unit (factorial_live hr)

theorem head_at (u : IntegralDual U) {r : ℕ} (hr : r < U.card) (y : F) :
    atInt (0 : F) (row u r y) = scale u r * y ^ r := by
  have hn : r < 11 := by
    have hu := Finset.card_le_univ U
    rw [ZMod.card] at hu
    exact lt_of_lt_of_le hr hu
  have hw := congrArg (fun x : ℤ => (x : F)) (row_top u hr y)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val] at hw
  apply mul_left_cancel₀ (factorial_live hn)
  rw [at_zero, hw, scale, ← mul_assoc,
    mul_comm (r.factorial : F), div_mul_cancel₀ _ (factorial_live hn), mul_comm]

theorem six_sum {R : Type} [AddCommMonoid R] (f : Fin 6 → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  rw [show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide : 0 ∉ ({1, 2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : 2 ∉ ({3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : 3 ∉ ({4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : 4 ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
