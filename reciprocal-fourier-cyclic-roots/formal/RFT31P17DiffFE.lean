module

public import RFT31P17Mirror

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- The multiples of two and of y¹³−1 are retained as an integer certificate. -/
theorem fe {R : Type} [CommRing R] {y : R}
    (h₂ : (2 : R) = 0) (hy : y ^ 13 = 1) :
    fPoly y * eMirror y = cross y := by
  calc
    _ = cross y +
        2 * (y ^ 2 + y ^ 5 + y ^ 6) +
        (y ^ 13 - 1) *
          (y + 3 * y ^ 2 + y ^ 3 + y ^ 4 + 3 * y ^ 5 +
           3 * y ^ 6 + y ^ 7 + y ^ 8 + y ^ 9 + y ^ 10) := by
      unfold fPoly eMirror cross
      ring
    _ = _ := by rw [h₂, hy]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
