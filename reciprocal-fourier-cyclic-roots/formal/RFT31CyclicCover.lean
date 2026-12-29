module

public import RFT31P17Literal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

theorem cover {P : Time → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h4 : P 4)
    (h5 : P 5) (h13 : P 13) (tri : ∀ {h : Time}, P h → P (3 * h))
    (neg : ∀ {h : Time}, P h → P (-h)) : ∀ h, P h := by
  intro h
  refine P17.time_cases (P := P) ?_ h
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact tri h1
  · exact h4
  · exact h5
  · exact tri h2
  · exact neg (tri (tri h5))
  · exact neg (tri (tri h2))
  · exact tri (tri h1)
  · exact tri (tri h4)
  · exact neg (tri h5)
  · exact tri h4
  · exact h13
  · exact neg (tri h4)
  · exact tri h5
  · exact neg (tri (tri h4))
  · exact neg (tri (tri h1))
  · exact tri (tri h2)
  · exact tri (tri h5)
  · exact neg (tri h2)
  · exact neg h5
  · exact neg h4
  · exact neg (tri h1)
  · exact neg h2
  · exact neg h1

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
