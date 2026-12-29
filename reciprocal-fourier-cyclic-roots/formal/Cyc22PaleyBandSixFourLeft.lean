module

public import Cyc22PaleyBandSixUpperRimDirected

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open Legendre.Kary.Signed.Laurent.FourierNewton

namespace BandSix

/-- Direct substitution into the actual owner. The remaining four
hypotheses are the original fields, without a replacement count. -/
theorem four_left (q : C22ProjectiveRoot) :
    FiveBands ↔
    bandTotal 7 = 1587520 ∧ bandTotal 8 = 11301400 ∧
    bandTotal 9 = 8712000 ∧ bandTotal 10 = 29040000 := by
  constructor
  · exact fun h => ⟨h.seven,h.eight,h.nine,h.ten⟩
  · rintro ⟨h₇,h₈,h₉,h₁₀⟩
    exact {
      six := Upper.width_six q
      seven := h₇
      eight := h₈
      nine := h₉
      ten := h₁₀ }

end BandSix

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
