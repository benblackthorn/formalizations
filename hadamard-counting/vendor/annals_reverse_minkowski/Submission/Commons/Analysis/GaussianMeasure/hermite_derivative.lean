/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.RingTheory.Polynomial.Hermite.Basic

@[expose] public section

open Polynomial

namespace Commons.Analysis.GaussianMeasure

/-- The formal derivative of the probabilists' Hermite polynomial `He_m` is
`m · He_{m-1}` for `m > 0`. In degree zero the derivative is zero. -/
theorem hermite_derivative_poly (m : ℕ) :
    Polynomial.derivative (Polynomial.hermite m) =
      Polynomial.C (m : ℤ) * Polynomial.hermite (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Polynomial.hermite_succ]
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_C_mul]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hcast : Polynomial.C ((m + 1 + 1 : ℕ) : ℤ) =
          Polynomial.C ((m + 1 : ℕ) : ℤ) + 1 := by
        rw [show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
        rw [map_add, map_one]
      rw [hcast, Polynomial.hermite_succ m]
      ring


end Commons.Analysis.GaussianMeasure
