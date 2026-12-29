module

public import Cyc22TwelveSingleSevenTranslate

/-! One affine fifth power controls the whole actual signed pencil. No choice of a field point is
  needed. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {M N : Finset K} {A B : Polynomial K}

theorem pencil_factor (h : Pencil M N A B) :
    ∃ (k e : K), (e = 1 ∨ e = -1) ∧
      A = C e * ((X + C k)^5 * B) ∧ (k ≠ 0 → B.eval (-k) = 0) := by
  obtain ⟨P,Q,hQ,ha,hp,hq,hA,hB⟩ := short_quotient h
  have hw := wronskian hA ha hp hq
  obtain ⟨k,hk⟩ := proportional hQ (by omega) (by omega) hw
  rw [hk] at hA hB
  have hs := translated_square hA hB
  let W := (X + C k)^5 * B
  have hd : (A-W)*(A+W) = 0 := by
    rw [show (A-W)*(A+W) = A^2 - W^2 by ring]
    exact sub_eq_zero.mpr hs
  rcases mul_eq_zero.mp hd with hd|hd
  · refine ⟨k,1,.inl rfl,?_,exceptional_root hB⟩
    rw [map_one, one_mul]
    exact sub_eq_zero.mp hd
  · refine ⟨k,-1,.inr rfl,?_,exceptional_root hB⟩
    rw [map_neg, map_one, neg_mul, one_mul]
    change A = -W
    linear_combination hd

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
