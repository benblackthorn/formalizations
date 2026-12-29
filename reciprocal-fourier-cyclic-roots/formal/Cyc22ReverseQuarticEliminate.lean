module

public import Cyc22ReverseQuarticMoments
public import Cyc22ReverseQuarticScale

/-! Use one cubic level and one fourth-order linear coefficient at all three short columns. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {H Y D : Keys} {p : F}

theorem cubic_level (h : Forcing H Y D p) (hm : moment H Y 3 ≠ 0)
    {t v : F} (ht : t ∈ D) (hv : v ∈ D) :
    t^3 + 6*(-p/20)*t = v^3 + 6*(-p/20)*v := by
  rw [← sixfold, ← sixfold]
  exact congrArg (fun a : F => a*6) (mul_left_cancel₀ hm (h.cubic t ht v hv))

theorem remainder (h : Forcing H Y D p) (hy : Y.card = 3) (w t L : F)
    (hl : t^3 + 6*(-p/20)*t = L) :
    fourth H Y p w t * 24 =
      (6*(-p/20)*(∑ x ∈ Y, x) + 12*(p*(∑ z ∈ H, z)/30))*moment H Y 3*t^2 +
      ((∑ x ∈ Y, x)*moment H Y 3*L + 24*w)*t := by
  rw [fourth, clear_fourth, reduce_fourth h hy]
  linear_combination ((∑ x ∈ Y, x) * moment H Y 3 * t)*hl

theorem hole_sum (h : Forcing H Y D p) (hy : Y.card = 3) (hd : D.card = 3)
    (hm : moment H Y 3 ≠ 0) : (∑ z ∈ H, z) + 2*(∑ x ∈ Y, x) = 0 := by
  obtain ⟨d,hd'⟩ := Finset.card_pos.mp (show 0 < D.card by rw [hd]; decide)
  have hp : p ≠ 0 := cubic_parameter hd (fun _ ht _ hv => cubic_level h hm ht hv)
  let L := d^3 + 6*(-p/20)*d
  obtain ⟨w,hw⟩ := h.quartic
  let A := (6*(-p/20)*(∑ x ∈ Y, x) + 12*(p*(∑ z ∈ H, z)/30))*moment H Y 3
  let B := (∑ x ∈ Y, x)*moment H Y 3*L + 24*w
  have hr (t : F) (ht : t ∈ D) : fourth H Y p w t * 24 = A*t^2 + B*t :=
    remainder h hy w t L (cubic_level h hm ht hd')
  have ha : A = 0 := (constant_three hd 0 A B (by
    intro t ht v hv
    rw [sub_zero, sub_zero, ← hr t ht, ← hr v hv, hw t ht v hv])).1
  exact coefficient_zero hp ((mul_eq_zero.mp ha).resolve_right hm)

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
