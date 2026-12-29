module

public import Cyc22PaleyBandSixWave

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Cubic

variable (q : C22ProjectiveRoot) (d x y z : F)

/-- Wave sum of a triple at twice the step. -/
@[expose] def pairSum :=
  capWave q (2*d*x) + capWave q (2*d*y) + capWave q (2*d*z)

/-- Odd wave combination involving the step and its triple. -/
@[expose] def signature (r : F) :=
  capWave q (r*(3*d)) - capWave q (r*(-(3*d))) -
    pairSum q d x y z * capWave q (r*d) +
    pairSum q (-d) x y z * capWave q (r*(-d))

/-- The same primitive component is used for all six terms. -/
theorem first (h : x+y+z = 0) : signature q d x y z x = 0 := by
  have hz : z = -(x+y) := by
    calc
      z = x+y+z + -(x+y) := by ring
      _ = -(x+y) := by rw [h,zero_add]
  subst z
  simp only [signature,pairSum,add_mul,← capWave_add]
  rw [show 2*d*x+x*d = x*(3*d) by ring,
      show 2*(-d)*x+x*(-d) = x*(-(3*d)) by ring,
      show 2*(-d)*y+x*(-d) = 2*d*(-(x+y))+x*d by ring,
      show 2*(-d)*(-(x+y))+x*(-d) = 2*d*y+x*d by ring]
  ring

theorem rotates (r : F) : signature q d x y z r = signature q d y z x r := by
  unfold signature pairSum
  ring

theorem on_triple (h : x+y+z = 0) {r : F} (hr : r ∈ ({x,y,z} : Keys)) :
    signature q d x y z r = 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with hr|hr|hr <;> subst r
  · exact first q d _ _ _ h
  · rw [rotates]
    exact first q d _ _ _ (by rw [← h]; ring)
  · rw [rotates,rotates q d y z x]
    exact first q d _ _ _ (by rw [← h]; ring)

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
