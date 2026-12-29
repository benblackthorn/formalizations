module

public import Cyc22BandEight64NoHoleDivideRows
public import Cyc22BandEight64NoHoleExpNine

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

/-- Power divided by the factorial in the field of eleven elements. -/
@[expose] def waveCoeff (t : F₁₁) (k : ℕ) : F₁₁ :=
  t^k * (k.factorial : F₁₁)⁻¹

theorem power_read (x t : F₁₁) (k : ℕ) (hk : k < 10) :
    (expNine^(x.val*t.val)).coeff k = x^k * waveCoeff t k := by
  rw [expNine_power _ _ hk,Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,mul_pow,mul_assoc,waveCoeff]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
