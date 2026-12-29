module

public import RFT31PrimitiveStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

/-- The actual complementary row vanishes at every occupied position
of the selected block. This difference keeps its odd frequencies. -/
noncomputable abbrev deltaPair (x v : ZMod n → ℂ) (z : ZMod n) :=
  (x-v) z - (x-v) (z+middle n)

/-- Fourier coefficient shifted by a character at the negative offset. -/
noncomputable abbrev ray (ω : ℂ) (x : ZMod n → ℂ) (z k : ZMod n) :=
  character ω k (-z) * transform ω x k

/-- Signed coefficients for the pair of labels 5 and 15. -/
abbrev quarterReal (j : ZMod 20) : ℤ :=
  if j.val % 4 = 0 then 1 else if j.val % 4 = 2 then -1 else 0

/-- Imaginary-part signs for successive powers of the fourth root of unity. -/
abbrev quarterImag (j : ZMod 20) : ℤ :=
  if j.val % 4 = 1 then 1 else if j.val % 4 = 3 then -1 else 0

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
