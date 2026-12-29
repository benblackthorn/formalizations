module

import Cyc22SevenGauss
public import Cyc22PlaneSignedMoments

/-! Removing exactly the pole and exactly one value gives the pair moment minus one. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming fifth_sign → fifth_values

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem pair_sum {a b : F} (hab : a ≠ b) :
    (∑ x : F, tone (x - a) * tone (x - b)) = -1 := by
  have h : (∑ x ∈ Finset.univ.erase b, tone (x - a) * tone (x - b)) =
      ∑ u ∈ Finset.univ.erase (1 : F), tone u := by
    apply Finset.sum_bij (fun x _ => (x - a) / (x - b))
    · intro x hx
      exact Finset.mem_erase.mpr ⟨quotient_ne hab (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
    · intro x hx y hy e
      have xne := (Finset.mem_erase.mp hx).1
      have yne := (Finset.mem_erase.mp hy).1
      let u := (y - a) / (y - b)
      have ex : (u - 1) * x = u * b - a := (quotient_coordinate xne).mp e
      have ey : (u - 1) * y = u * b - a := (quotient_coordinate yne).mp rfl
      exact mul_left_cancel₀ (sub_ne_zero.mpr (quotient_ne hab yne)) (ex.trans ey.symm)
    · intro u hu
      obtain ⟨x, hx, e⟩ := quotient_hit hab (Finset.mem_erase.mp hu).1
      exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, e⟩
    · intro x hx
      exact quotient_tone (Finset.mem_erase.mp hx).1
  have e := Finset.sum_erase_add Finset.univ tone (Finset.mem_univ (1 : F))
  rw [tone_sum, tone_one] at e
  rw [← Finset.sum_erase_add Finset.univ (fun x => tone (x - a) * tone (x - b))
    (Finset.mem_univ b), sub_self, tone_zero, mul_zero, add_zero, h]
  exact eq_neg_of_add_eq_zero_left e

theorem opposite_key (a b : F) : tone (a - b) = -tone (b - a) := by
  rw [← tone_neg, neg_sub]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
