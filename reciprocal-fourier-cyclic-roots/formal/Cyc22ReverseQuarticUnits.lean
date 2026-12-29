module

public import Cyc22ReverseOverlapMoments
import Mathlib.Data.ZMod.Basic

/-! Only integer denominator checks are used. In particular a cube has at most one preimage. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem unit_cast (n : ℕ) (h : ¬ 11 ∣ n) : (n : F) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n 11).not.mpr h

theorem ne2 : (2 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 2 (by decide)

theorem ne3 : (3 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 3 (by decide)

theorem ne4 : (4 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 4 (by decide)

theorem ne5 : (5 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 5 (by decide)

theorem ne6 : (6 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 6 (by decide)

theorem ne20 : (20 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 20 (by decide)

theorem ne24 : (24 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 24 (by decide)

theorem ne30 : (30 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using unit_cast 30 (by decide)

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
