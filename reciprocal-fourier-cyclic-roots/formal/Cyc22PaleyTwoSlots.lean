module

public import Cyc22PaleyCentredPowers
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Once 1,x,y are fixed, the first power sum determines the
missing partner of z. Only a quadratic test in the single site z
remains. There is no mask, rank or count input. -/
@[expose] def twoSlots (x y : F) : Keys :=
  ((interiorNine.erase x).erase y).filter fun z =>
    1+x^2+y^2+z^2+(1+x+y+z)^2 = 0

/-- Eleven scalar values for each of x,y; at most nine sites in
the inner test. Exclude both selected values before measuring it. -/
theorem two_slots_square : ∀ x y : F, x ∈ interiorNine → y ∈ interiorNine →
    x ≠ y → 2 ≤ (twoSlots x y).card → x ∈ colour false := by
  decide

private theorem last_pair {x y z w : F}
    (h₁ : 1 + (x + (y + (z+w))) = 0)
    (h₂ : 1 + (x^2 + (y^2 + (z^2+w^2))) = 0) :
    1+x^2+y^2+z^2+(1+x+y+z)^2 = 0 := by
  have he : 1+x+y+z = -w := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc] using h₁
  rw [he,neg_sq]
  simpa only [add_assoc] using h₂

theorem four_slots {x y z w : F}
    (hx : x ∈ interiorNine) (hy : y ∈ interiorNine)
    (hz : z ∈ interiorNine) (hw : w ∈ interiorNine)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h₁ : 1 + (x + (y + (z+w))) = 0)
    (h₂ : 1 + (x^2 + (y^2 + (z^2+w^2))) = 0) : x ∈ colour false := by
  have h₃ : z ∈ twoSlots x y := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hyz.symm,Finset.mem_erase.mpr ⟨hxz.symm,hz⟩⟩,last_pair h₁ h₂⟩
  have h₄ : w ∈ twoSlots x y := by
    rw [add_comm z w] at h₁
    rw [add_comm (z^2) (w^2)] at h₂
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hyw.symm,Finset.mem_erase.mpr ⟨hxw.symm,hw⟩⟩,last_pair h₁ h₂⟩
  exact two_slots_square x y hx hy hxy
    (Finset.one_lt_card.mpr ⟨z,h₃,w,h₄,hzw⟩)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
