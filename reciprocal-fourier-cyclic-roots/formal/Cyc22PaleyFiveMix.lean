module

public import Cyc22PaleyReverseShift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Rectangular product substitution before alternation. -/
@[expose] def fiveMix (f : F → F → F → F) (x y z a b c : F) : F :=
  (f (x*a) (y*b) (z*c) - f (x*a) (y*c) (z*b)) +
  (f (x*b) (y*c) (z*a) - f (x*b) (y*a) (z*c)) +
  (f (x*c) (y*a) (z*b) - f (x*c) (y*b) (z*a))

/-- Sum of a monomial over all six permutations of the exponents. -/
@[expose] def fiveSym (i j k : ℕ) (x y z : F) : F :=
  x^i*y^j*z^k + x^i*y^k*z^j + x^j*y^k*z^i +
    x^j*y^i*z^k + x^k*y^i*z^j + x^k*y^j*z^i

/-- Alternating sum of a monomial over all six permutations. -/
@[expose] def fiveAlt (i j k : ℕ) (x y z : F) : F :=
  x^i*y^j*z^k - x^i*y^k*z^j + x^j*y^k*z^i -
    x^j*y^i*z^k + x^k*y^i*z^j - x^k*y^j*z^i

variable (x y z a b c : F)

theorem five_mix_add (f g : F → F → F → F) :
    fiveMix (fun u v w => f u v w + g u v w) x y z a b c =
      fiveMix f x y z a b c + fiveMix g x y z a b c := by
  unfold fiveMix
  ring

theorem five_mix_scale (m : F) (f : F → F → F → F) :
    fiveMix (fun u v w => m * f u v w) x y z a b c =
      m * fiveMix f x y z a b c := by
  simp only [fiveMix,mul_sub,mul_add]

/-- A product of two alternants, with repeated powers cancelling exactly. -/
theorem five_mix_sym (i j k : ℕ) :
    fiveMix (fiveSym i j k) x y z a b c =
      fiveAlt i j k x y z * fiveAlt i j k a b c := by
  simp only [fiveMix,fiveSym,fiveAlt,mul_pow]
  ring

theorem five_alt_rep (i j : ℕ) : fiveAlt i i j x y z = 0 := by
  unfold fiveAlt
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
