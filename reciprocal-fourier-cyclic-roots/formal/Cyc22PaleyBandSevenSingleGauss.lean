module

import Cyc22DigitsLabelCentralFlatEleventh
public import Cyc22PaleyBandSevenSingleFifthRoots
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

theorem tone_pow (q : C22ProjectiveRoot) (k : F) (j : ℕ) :
    capWave q ((j : F)*k) = capWave q k ^ j := by
  induction j with
  | zero => rw [Nat.cast_zero,zero_mul,capWave_zero,pow_zero]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,capWave_add,ih,pow_succ]

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming wave_order → tone_one

/-- Geometric sum of the powers from zero through ten. -/
@[expose] def elevenSum (z : ℂ) :=
  1+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10

theorem tone_sum (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) :
    elevenSum (capWave q k) = 0 := by
  have hz : capWave q k ≠ 1 := by
    intro he
    apply hk
    apply ZMod.val_injective 11
    apply (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_inj
      (ZMod.val_lt _) (ZMod.val_lt _)
    exact he.trans (capWave_zero q).symm
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  rw [mul_zero,elevenSum]
  linear_combination tone_one q k

/-- Sum of waves over the given key set. -/
@[expose] def gauss (q : C22ProjectiveRoot) (K : Keys) : ℂ :=
  ∑ x ∈ K, capWave q x

/-- Polynomial with unit coefficients at the five quadratic residue exponents. -/
@[expose] def sparse (z : ℂ) := z+z^3+z^4+z^5+z^9

theorem gauss_at (q : C22ProjectiveRoot) {K : Keys}
    (h : Half K) {k : F} (hk : k ∈ K) : gauss q K = sparse (capWave q k) := by
  have hn : k ≠ 0 := fun he => half_nonzero h (he ▸ hk)
  have hi : Function.Injective (fun u : F => u*k) := fun _ _ => mul_right_cancel₀ hn
  rw [gauss,scaled_unity h hk,Finset.sum_image hi.injOn,unity_sum]
  change capWave q (1*k) + (capWave q (((3 : ℕ) : F)*k) +
    (capWave q (((4 : ℕ) : F)*k) + (capWave q (((5 : ℕ) : F)*k) +
      capWave q (((9 : ℕ) : F)*k)))) = _
  rw [one_mul,tone_pow,tone_pow,tone_pow,tone_pow,sparse]
  ring

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
