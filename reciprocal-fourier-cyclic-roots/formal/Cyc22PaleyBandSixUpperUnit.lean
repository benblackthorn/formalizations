module

public import Cyc22PaleyBandSixUpperTables
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

variable {Z : Keys} {r : ℕ}

/-- Constant coefficient of the adjusted diagonal row. -/
abbrev origin (u : IntegralDual Z) (r : ℕ) : F := (adjust u r r 1).coeff 0

theorem origin_ne (u : IntegralDual Z) (hr : r < 11) : origin u r ≠ 0 :=
  adjust_unit u hr (by simp)

theorem point (u : IntegralDual Z) (hr : r < Z.card) (hb : r < 11) (x : F) :
    atInt (0 : F) (row u r x) = x ^ r * origin u r := by
  have h := congrArg (fun P : Polynomial F => P.coeff 0)
    (adjust_row u hb (le_refl _) x 1)
  simp only [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_pow,
    mul_one] at h
  simp only [← Polynomial.coeff_zero_eq_eval_zero] at h
  rw [row_origin u hr,unitFactor_zero,one_pow,one_mul,at_origin parameter_divisible] at h
  exact h.symm

theorem cancel {u : IntegralDual Z} {a : F} (hr : r < 11)
    (h : origin u r * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left (origin_ne u hr)

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
