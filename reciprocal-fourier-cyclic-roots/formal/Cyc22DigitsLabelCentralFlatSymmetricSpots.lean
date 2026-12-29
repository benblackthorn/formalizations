module

public import Cyc22DigitsLabelCentralFlatSymmetricUpper
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Images of the key set under multiplication by the given residue. -/
abbrev initialSpots (C : Keys) (x : F) := C.image (fun a => a*x)
/-- Images of the key set under dilation about one. -/
abbrev shiftedSpots (C : Keys) (x : F) := C.image (fun a => 1+a*(x-1))

theorem drift_spots (C : Keys) {x : F} (hx : Ordinary x) :
    drift C x = (∑ i ∈ initialSpots C x, spot i) - ∑ i ∈ shiftedSpots C x, spot i := by
  have hi : Function.Injective (fun a : F => a*x) := fun _ _ => mul_right_cancel₀ hx.1
  have hj : Function.Injective (fun a : F => 1+a*(x-1)) := by
    intro a b e
    exact mul_right_cancel₀ (sub_ne_zero.mpr hx.2) (add_left_cancel e)
  rw [drift,Finset.sum_sub_distrib,initialSpots,shiftedSpots,
    Finset.sum_image hi.injOn,Finset.sum_image hj.injOn]

/-- A disjoint comparison; equality after merging duplicate
spots would not suffice. -/
theorem crossed_spots {C : Keys} {s t : F} (hs : Ordinary s) (ht : Ordinary t)
    (h₀ : Disjoint (initialSpots C s) (shiftedSpots C t))
    (h₁ : Disjoint (initialSpots C t) (shiftedSpots C s))
    (he : initialSpots C s ∪ shiftedSpots C t = initialSpots C t ∪ shiftedSpots C s) :
    stencil C s = stencil C t := by
  rw [interior_eq C hs ht,drift_spots C hs,drift_spots C ht,sub_eq_sub_iff_add_eq_add,
    ← Finset.sum_union h₀,← Finset.sum_union h₁,he]

theorem symmetric_band : InBand 1 0 symmetricFour :=
  ⟨⟨one_ne_zero,by decide,by decide⟩,by decide,by decide⟩

theorem first_symmetric : Collision symmetricFour 3 4 := by
  refine ⟨symmetric_band,by decide,crossed_spots (by decide) (by decide) ?_ ?_ ?_⟩
  · exact Finset.disjoint_iff_inter_eq_empty.mpr (by decide)
  · exact Finset.disjoint_iff_inter_eq_empty.mpr (by decide)
  · decide

theorem symmetric_fixed : reflected symmetricFour = symmetricFour := by decide

theorem second_symmetric (q : C22ProjectiveRoot) : Collision symmetricFour 8 9 := by
  have he := first_symmetric.reflect q
  have h (i : F) : ruler 3 4 i = i-3 := by
    rw [ruler,C22Digits.Center.localKey,show (4 : F)-3 = 1 by decide,div_one]
  rw [symmetric_fixed,h,h,show (0 : F)-3 = 8 by decide,show (1 : F)-3 = 9 by decide] at he
  exact he

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
