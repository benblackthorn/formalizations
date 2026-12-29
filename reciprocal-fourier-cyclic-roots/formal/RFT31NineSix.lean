module

public import RFT31NineOrbitDefinitions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem six {P : Fin 6 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2)
    (h₃ : P 3) (h₄ : P 4) (h₅ : P 5) (u : Fin 6) : P u := by
  fin_cases u
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
