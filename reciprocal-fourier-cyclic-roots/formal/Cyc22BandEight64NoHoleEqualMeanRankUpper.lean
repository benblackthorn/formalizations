module

public import Cyc22BandEight64NoHoleEqualMeanRankLower

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

local notation "F₆₇" => ZMod 67

/-- A cyclic coefficient array is evaluated in a ring with an eleventh root.
For the upper bound it suffices to know that the root has eleventh power one. -/
@[expose] def packetRead {R : Type*} [CommRing R] (z : R) (u : F₁₁ → ℤ) : R :=
  ∑ t, (u t : R) * z^t.val

theorem phase_nat_mod {ξ : ℂ} (hp : ξ^11 = 1) (n : ℕ) : ξ^((n : F₁₁).val) = ξ^n := by
  rw [ZMod.val_natCast]
  calc
    ξ^(n%11) = ξ^(n%11 + 11*(n/11)) := by
      rw [pow_add, pow_mul ξ 11, hp, one_pow, mul_one]
    _ = ξ^n := by rw [Nat.mod_add_div]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
