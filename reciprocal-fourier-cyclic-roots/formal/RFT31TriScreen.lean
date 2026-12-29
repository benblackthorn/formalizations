module

public import RFT31TriSubtotal
import RFT31RigidMasks

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

variable {ξ ω : ℂ} {w : Word}

/-- The first conjunct is the precise formula for every rational target.
The second, separate conjunct is the divisibility obstruction. -/
theorem traced_screen (hp : accepted w) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) : twoTests (energy w ξ ω) := by
  have hf : energy w ξ ω = fromLags w ξ ω := funext (fourier w hξ hω)
  rw [hf]
  have hr := scalar_subtotal hp hξ hω
  refine ⟨hr, ?_⟩
  intro S z hs
  apply extreme_card S z
  have hq : ((26 * (z : ℚ) : ℚ) : ℂ) = 26 * (z : ℂ) := by norm_num
  rw [← hq]
  exact hr S _ (hs.trans hq.symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
