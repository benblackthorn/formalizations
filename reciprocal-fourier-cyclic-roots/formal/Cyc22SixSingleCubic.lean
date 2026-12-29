module

public import Cyc22SixSingleData

/-! Two adjacent fifth powers cannot both be fixed on four distinct directions. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem cubic_root {a b c d x y : F} (h : x ≠ y)
    (hx : a*x^3 + b*x^2 + c*x + d = 0)
    (hy : a*y^3 + b*y^2 + c*y + d = 0) :
    a*(x^2+x*y+y^2) + b*(x+y) + c = 0 := by
  have h₀ : (x-y)*(a*(x^2+x*y+y^2) + b*(x+y) + c) = 0 := by
    calc
      _ = a*x^3 + b*x^2 + c*x + d - (a*y^3 + b*y^2 + c*y + d) := by ring
      _ = 0 := by rw [hx, hy, sub_self]
  exact (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr h)

theorem second_difference {a b c d x y z : F}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^3 + b*x^2 + c*x + d = 0)
    (hy : a*y^3 + b*y^2 + c*y + d = 0)
    (hz : a*z^3 + b*z^2 + c*z + d = 0) :
    a*(x+y+z) + b = 0 := by
  have h : (y-z)*(a*(x+y+z)+b) = 0 := by
    calc
      _ = a*(x^2+x*y+y^2) + b*(x+y) + c - (a*(x^2+x*z+z^2) + b*(x+z) + c) := by ring
      _ = 0 := by rw [cubic_root hxy hx hy, cubic_root hxz hx hz, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hyz)

theorem cubic_four {a b c d : F} (ha : a ≠ 0) {E : Finset F} (he : E.card = 4)
    (hr : ∀ x ∈ E, a*x^3 + b*x^2 + c*x + d = 0) : False := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  have he' := Finset.card_erase_of_mem hx
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (E.erase x).card by omega)
  have he'' := Finset.card_erase_of_mem hy
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((E.erase x).erase y).card by omega)
  have he''' := Finset.card_erase_of_mem hz
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (show 0 < (((E.erase x).erase y).erase z).card by omega)
  simp only [Finset.mem_erase] at hy hz hw
  have h₁ := second_difference hy.1.symm hz.2.1.symm hz.1.symm
    (hr x hx) (hr y hy.2) (hr z hz.2.2)
  have h₂ := second_difference hy.1.symm hw.2.2.1.symm hw.2.1.symm
    (hr x hx) (hr y hy.2) (hr w hw.2.2.2)
  apply (mul_ne_zero ha (sub_ne_zero.mpr hw.1))
  calc
    _ = a*(x+y+w)+b - (a*(x+y+z)+b) := by ring
    _ = 0 := by rw [h₂, h₁, sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
