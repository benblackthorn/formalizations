module

public import BHP3GaussCentered


public section

/- Active translation: the coefficient at a of Nₓ f is f(move (-x) a).
The character weight of Nₓ is χ(-νx); (2d)² is 1/25 when 10d=1. -/
namespace BHP3Rect.Gauss

variable {K : Type*} [CommRing K]

/-- Fourier component at `ν` obtained by weighted translation averaging with scale `(2d)²`. -/
@[expose] def Q (χ : Phase K) (d : K) (ν : Plane) (f : Tape K) (a : Site) : K :=
  (2*d)^2 * ∑ x : Plane, χ.val (-pairing ν x) * f (move (-x) a)

end BHP3Rect.Gauss
