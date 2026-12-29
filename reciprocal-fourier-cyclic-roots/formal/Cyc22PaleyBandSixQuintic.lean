module

public import Cyc22PaleyBandSixWave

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

namespace Skew

/-- Two reciprocal pairs of roots; the missing fourth coefficient
fixes the fifth factor. -/
@[expose] def rev (s t x : ℂ) := (x^2-s*x+1) * (x^2-t*x+1)
/-- Reversed factor multiplied by the linear term with the trace sum. -/
@[expose] def skew (s t x : ℂ) := rev s t x * (x+(s+t))

theorem sparse (s t x : ℂ) :
    skew s t x = s+t + (1-(s+t)^2)*x +
      ((s+t)*(s*t+1))*x^2 + (s*t+2-(s+t)^2)*x^3 + x^5 := by
  rw [skew,rev]
  ring

theorem reciprocal {x y : ℂ} (h : x*y=1) (s t : ℂ) :
    rev s t x = x^4 * rev s t y := by
  have h₂ (u : ℂ) : x^2 - u*x + 1 = x^2 * (y^2 - u*y + 1) := by
    calc
      _ = (x*y)^2 - u*x*(x*y) + x^2 := by rw [h]; ring
      _ = _ := by ring
  rw [rev,rev,h₂ s,h₂ t]
  ring

variable (q : C22ProjectiveRoot) (a : F)

theorem rot_mul (i j : F) : rotor q a i * rotor q a j = rotor q a (i+j) := by
  rw [rotor,rotor,rotor,← capWave_add,add_mul]

theorem rot_one : rotor q a 0 = 1 := by rw [rotor,zero_mul,capWave_zero]

theorem rot_inv (i : F) : rotor q a i * rotor q a (-i) = 1 := by
  rw [rot_mul,add_neg_cancel,rot_one]

theorem rot_pow (i : F) (n : ℕ) : rotor q a i ^ n = rotor q a (i*n) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,mul_zero,rot_one]
  | succ n ih => rw [pow_succ,ih,rot_mul,Nat.cast_succ,mul_add,mul_one]

/-- Rotor sum at opposite indices. -/
@[expose] def tracePair (i : F) := rotor q a i + rotor q a (-i)

theorem phase_balance :
    rotor q a 1 ^ 4 * (rotor q a 1 + (tracePair q a 2 + tracePair q a 5)) =
      rotor q a (-1) + (tracePair q a 2 + tracePair q a 5) := by
  rw [rot_pow,show (1:F)*(4:ℕ) = 4 by decide]
  simp only [tracePair,mul_add,rot_mul,
    show (4:F)+1 = 5 by decide,show (4:F)+2 = -5 by decide,
    show (4:F)+(-2) = 2 by decide,show (4:F)+5 = -2 by decide,
    show (4:F)+(-5) = -1 by decide]
  ring

/-- Skew polynomial evaluated at a rotor with its two paired traces. -/
@[expose] def response (r : F) :=
  skew (tracePair q a 2) (tracePair q a 5) (rotor q a r)

theorem twin_value : response q a 1 = response q a (-1) := by
  rw [response,response,skew,skew,reciprocal (rot_inv q a 1)]
  rw [mul_comm (rotor q a 1 ^ 4),mul_assoc,phase_balance]

end Skew

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
