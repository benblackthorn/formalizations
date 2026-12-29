module

public import Cyc22SevenColourMinor

/-!
# Low signed moments without Pascal-polynomial hypotheses

The raw powers use no factorial normalization. The cubic and quartic moments of
the full determinant detect the second and third minority equations, respectively.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open CentralFold
attribute [local instance] primeFact

/-- Ordered quadratic determinant. -/
@[expose] def vand (u v w : F) : F := (v-u)*(w-u)*(w-v)

/-- Single-site contribution to the alternating moment, before the minus in T. -/
@[expose] def singleMoment (g : F → F) (u v w r : F) : F :=
  pairWith g (shifts u v (r*w) 2) + pairWith g (shifts v w (r*u) 2) +
    pairWith g (shifts w u (r*v) 2) - pairWith g (shifts w v (r*u) 2) -
    pairWith g (shifts u w (r*v) 2) - pairWith g (shifts v u (r*w) 2)

private theorem pulse_mod (w : F) : (pulse w : F) = 0 := by
  by_cases h : w = 0
  · rw [pulse, ite_eq_left h]
    decide
  · rw [pulse, ite_eq_right h, Int.cast_zero]

private theorem product_moment (g : F → F) (E : Finset F) (u v w : F) :
    pairWith g (productRow E u v w) = -(∑ r ∈ E, pairWith g (shifts u v (r*w) 2)) := by
  have hz : pairWith g (shifts u v 0 (pulse w)) = 0 := by
    simp only [shifts, map_add, map_sub, coin_read, pulse_mod, zero_mul, sub_zero, zero_add]
  rw [productRow, map_sub, map_sum, hz, zero_sub]

private theorem collect (g : F → F) (E : Finset F) (u v w : F) :
    pairWith g (colourMinor E u v w) = -(∑ r ∈ E, singleMoment g u v w r) := by
  simp only [colourMinor, map_add, map_sub, product_moment, singleMoment,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private theorem third_shift (u v t : F) :
    pairWith (fun i : F => i^3) (shifts u v t 2) = 8*v*(3*u^2+v^2+3*t^2) := by
  simp only [shifts, map_add, map_sub, coin_read, Int.cast_ofNat]
  ring

private theorem fourth_shift (u v t : F) :
    pairWith (fun i : F => i^4) (shifts u v t 2) = 32*v*t*(3*u^2+v^2+t^2) := by
  simp only [shifts, map_add, map_sub, coin_read, Int.cast_ofNat]
  ring

/-- In the cubic moment the antisymmetric coefficient is 24 times the Vandermonde. -/
theorem third_site (u v w r : F) :
    singleMoment (fun i : F => i^3) u v w r = (24 * vand u v w)*(r^2-1) := by
  simp only [singleMoment, third_shift, vand]
  ring

/-- The extra factor u+v+w in the fourth moment must not be dropped. -/
theorem fourth_site (u v w r : F) :
    singleMoment (fun i : F => i^4) u v w r = (32 * vand u v w * (u+v+w))*(r^3-r) := by
  simp only [singleMoment, fourth_shift, vand]
  ring

/-- Both exact minority equations follow when one ordered minor vanishes as an
integral vector, provided the chosen three sites are distinct with nonzero sum. -/
theorem detect (E : Finset F) (u v w : F) (hV : vand u v w ≠ 0) (hs : u+v+w ≠ 0)
    (hz : colourMinor E u v w = 0) :
    (∑ r ∈ E, (r^2-1)) = 0 ∧ (∑ r ∈ E, (r^3-r)) = 0 := by
  have h₃ := collect (fun i : F => i^3) E u v w
  have h₄ := collect (fun i : F => i^4) E u v w
  rw [hz, map_zero] at h₃ h₄
  simp only [third_site, ← Finset.mul_sum] at h₃
  simp only [fourth_site, ← Finset.mul_sum] at h₄
  have hu : (24 : F) * vand u v w ≠ 0 :=
    mul_ne_zero (by decide) hV
  have hv : (32 : F) * vand u v w * (u+v+w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hV) hs
  exact ⟨(mul_eq_zero.mp (neg_eq_zero.mp h₃.symm)).resolve_left hu,
    (mul_eq_zero.mp (neg_eq_zero.mp h₄.symm)).resolve_left hv⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
