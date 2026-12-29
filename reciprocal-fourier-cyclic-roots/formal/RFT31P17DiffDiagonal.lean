module

public import RFT31P17Mirror

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- The multiples of two and of y¹³−1 are retained as an integer certificate. -/
theorem diagonal {R : Type} [CommRing R] {y : R}
    (h₂ : (2 : R) = 0) (hy : y ^ 13 = 1) :
    ePoly y * eMirror y + fPoly y * fMirror y = 1 := by
  calc
    _ = 1 +
        2 * (4 + 2 * y + y ^ 2 + 2 * y ^ 3 + 2 * y ^ 4 +
          y ^ 5 + y ^ 6 + y ^ 7 + y ^ 8 + 2 * y ^ 9 +
          2 * y ^ 10 + y ^ 11 + 2 * y ^ 12) +
        (y ^ 13 - 1) *
          (9 + 4 * y + 2 * y ^ 2 + 4 * y ^ 3 + 4 * y ^ 4 +
           y ^ 5 + y ^ 6 + y ^ 7 + y ^ 8) := by
      unfold ePoly eMirror fPoly fMirror
      ring
    _ = _ := by rw [h₂, hy]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
