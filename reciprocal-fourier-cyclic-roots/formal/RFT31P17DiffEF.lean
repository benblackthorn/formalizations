module

public import RFT31P17Mirror

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- The multiples of two and of y¹³−1 are retained as an integer certificate. -/
theorem ef {R : Type} [CommRing R] {y : R}
    (h₂ : (2 : R) = 0) (hy : y ^ 13 = 1) :
    ePoly y * fMirror y = cross y := by
  calc
    _ = cross y +
        2 * (y ^ 7 + y ^ 8 + y ^ 11) +
        (y ^ 13 - 1) *
          (y + y ^ 2) := by
      unfold ePoly fMirror cross
      ring
    _ = _ := by rw [h₂, hy]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
