module

public import RFT31T39WordStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

theorem allR {q : R → Prop}
    (h0 : q 0) (h1 : q 1) (h2 : q 2) (h3 : q 3) (h4 : q 4)
    (h5 : q 5) (h6 : q 6) (h7 : q 7) (h8 : q 8) (h9 : q 9)
    (h10 : q 10) (h11 : q 11) (h12 : q 12)
    (i : R) : q i := by
  have he : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
    j = 12 := by decide
  rcases he i with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> assumption

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word
