module

public import Cyc22PaleySevenFourSix

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

namespace Six

variable {K : Type} [CommRing K] (r : Six) (g : F → K)

/-- Elementary symmetric sum of degree 1 in the six transformed sites. -/
abbrev e1 := r.v.sym1 g + g r.x
/-- Elementary symmetric sum of degree 2 in the six transformed sites. -/
abbrev e2 := r.v.sym2 g + g r.x*r.v.sym1 g
/-- Elementary symmetric sum of degree 3 in the six transformed sites. -/
abbrev e3 := r.v.sym3 g + g r.x*r.v.sym2 g
/-- Elementary symmetric sum of degree 4 in the six transformed sites. -/
abbrev e4 := r.v.sym4 g + g r.x*r.v.sym3 g
/-- Elementary symmetric sum of degree 5 in the six transformed sites. -/
abbrev e5 := r.v.sym5 g + g r.x*r.v.sym4 g
/-- Elementary symmetric sum of degree 6 in the six transformed sites. -/
abbrev e6 := g r.x*r.v.sym5 g

/-- Monic polynomial whose six factors correspond to the transformed sites. -/
@[expose] def via (z : K) : K :=
  z^6 - r.e1 g*z^5 + r.e2 g*z^4 - r.e3 g*z^3 + r.e4 g*z^2 - r.e5 g*z + r.e6 g

theorem product (z : K) : r.via g z = (z-g r.x)*r.v.via g z := by
  unfold via e1 e2 e3 e4 e5 e6 Five.via
  ring

theorem vanishes {u : F} (hu : u ∈ r.sites) : r.via g (g u) = 0 := by
  rw [product]
  rcases Finset.mem_insert.mp hu with h|h
  · rw [h,sub_self,zero_mul]
  · rw [r.v.vanishes g h,mul_zero]

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
