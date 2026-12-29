module

public import Cyc22SquareParadeSign

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

/-- Only a row with a genuinely nonzero coefficient can be removed.
All retained rows continue to use the very same Fourier label. -/
theorem erased_sum {q : ℂ} {U V : Shore} {y : Site} {w : Site → ℂ}
    (hit : y∈U) (nz : w y≠0) (j : ↥V)
    (law : (∑ i∈U,w i*addr q i j.val)=0) :
    (∑ i∈U.erase y,((-1/w y)*w i)*addr q i j.val)=addr q y j.val := by
  have h := Finset.sum_erase_add U (fun i => w i*addr q i j.val) hit
  rw [law] at h
  simp only [mul_assoc,←Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left h]
  calc
    _ = -((-1/w y)*w y)*addr q y j.val := by ring
    _ = _ := by rw [div_mul_cancel₀ _ nz]; ring

/-- Matrix expressing the deleted coordinate using the remaining weighted entries. -/
@[expose] noncomputable def rowPlan (U : Shore) (y : Site) (w : Site → ℂ) :
    Matrix ↥U ↥(U.erase y) ℂ := Matrix.of fun i k =>
  if i.val=y then (-1/w y)*w k.val else if i.val=k.val then 1 else 0

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
