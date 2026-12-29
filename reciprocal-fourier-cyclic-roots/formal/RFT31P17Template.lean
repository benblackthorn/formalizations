module

public import RFT31P17Statement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- Colour of the first word of family 17. -/
abbrev digit (j : Time) := color false j

/-- The direction digit of the first word is one. -/
abbrev raised (j : Time) : Bool := ((shape 16).2 false j).val == 1

variable {R : Type} [CommRing R]

/-- Factor equal to the parameter on raised positions and one elsewhere. -/
abbrev bit (u : R) (j : Time) : R := if raised j then u else 1

/-- Cube-root letter multiplied by its parameter factor. -/
abbrev sample (ξ u : R) (j : Time) : R := ξ ^ digit j * bit u j

/-- Generating polynomial of the sampled word evaluated at the given point. -/
abbrev amplitude (ξ u y : R) : R :=
  ∑ j : Time, sample ξ u j * y ^ j.val

/-- Product of amplitudes at opposite frequencies with separate parameters. -/
abbrev weight (ξ ω u v : R) (k : Time) : R :=
  amplitude ξ u (ω ^ k.val) * amplitude (ξ ^ 2) v (ω ^ (26 - k.val))

/-- Lag product sum of samples with opposite colours and separate parameters. -/
abbrev lag (ξ u v : R) (h : Time) : R :=
  ∑ j : Time, sample ξ u (j + h) * sample (ξ ^ 2) v j

/-- Same ordered phase and time variables before and after specialization. -/
theorem map_weight {A : Type} [CommRing A] (f : R →+* A) (ξ ω u v : R) (k : Time) :
    f (weight ξ ω u v k) = weight (f ξ) (f ω) (f u) (f v) k := by
  have hb (z : R) (j : Time) : f (bit z j) = bit (f z) j := by
    unfold bit
    split <;> simp
  simp only [weight, amplitude, sample, map_sum, map_mul, map_pow, hb]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
