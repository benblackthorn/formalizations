module

public import Cyc22PaleyBandSixQuintic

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

namespace Skew

/-- Five skew crest offsets at zero, one, two, three and five. -/
@[expose] def crest : Keys := {0,1,2,3,5}
/-- Two opposite pairs at radii two and five. -/
@[expose] def poles : Keys := {2,-2,5,-5}

variable (q : C22ProjectiveRoot) (a : F)

theorem quadratic (i r : F) (hr : r = i ∨ r = -i) :
    rotor q a r ^ 2 - tracePair q a i * rotor q a r + 1 = 0 := by
  rw [tracePair]
  rcases hr with h|h <;> rw [h] <;> linear_combination -(rot_inv q a i)

theorem pole_zero {r : F} (h : r ∈ poles) : response q a r = 0 := by
  rw [response,skew,rev]
  have hp : (r=2 ∨ r= -2) ∨ (r=5 ∨ r= -5) := by
    simp only [poles,Finset.mem_insert,Finset.mem_singleton] at h
    exact (or_assoc.mpr h)
  rcases hp with e|e
  · rw [quadratic q a 2 r e,zero_mul,zero_mul]
  · rw [quadratic q a 5 r e,mul_zero,zero_mul]

/-- Sum of the paired rotor traces at two and five. -/
@[expose] def a₀ := tracePair q a 2 + tracePair q a 5
/-- One minus the square of the combined trace. -/
@[expose] def a₁ := 1 - a₀ q a ^ 2
/-- Combined trace times the adjusted product of the two traces. -/
@[expose] def a₂ := a₀ q a * (tracePair q a 2 * tracePair q a 5 + 1)
/-- Adjusted trace product less the square of the trace sum. -/
@[expose] def a₃ := tracePair q a 2 * tracePair q a 5 + 2 - a₀ q a ^ 2

theorem spectrum (r : F) :
    a₀ q a * rotor q a (r*0) + a₁ q a * rotor q a (r*1) +
      a₂ q a * rotor q a (r*2) + a₃ q a * rotor q a (r*3) +
      1 * rotor q a (r*5) = response q a r := by
  rw [response,sparse,rot_pow,rot_pow,rot_pow]
  simp only [a₃,a₂,a₁,a₀,Nat.cast_ofNat,mul_zero,rot_one,mul_one,one_mul]

end Skew

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
