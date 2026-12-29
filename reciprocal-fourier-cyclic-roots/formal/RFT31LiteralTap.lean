module

public import Mathlib.Basic.Complex.Basic

public section

namespace RFT31.OriginalSix.LiteralTap

noncomputable section

/-- Literal positive Fourier phase at one labelled time. -/
@[expose] def tap (q z w : ℂ) (i c : ℕ) (h : ℤ) : ℂ :=
  w^i * (q^c * z^h)

end
end RFT31.OriginalSix.LiteralTap
