module

public import Cyc22PaleyEightNoSpareTriple

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FiveCut

/-- Vandermonde-weighted power sum over the appended sites. -/
abbrev powerAt (Y : Keys) (m : CentralFold.TripleJets.Labels) (i : ℕ) :=
  ∑ u ∈ Y, u^i * weight m u

/-- The first two vanishing moments force the second to be nonzero,
and forbid the third from having ratio equal to the omitted-site sum. -/
theorem triple_obstruction {Y : Keys} {m : CentralFold.TripleJets.Labels}
    (a : Y.card = 3) (b : Clean m) (c : ∀ i ∈ Y, i ∉ Sites m)
    (p : powerAt Y m 0 = 0) (l : powerAt Y m 1 = 0) :
    powerAt Y m 2 ≠ 0 ∧ powerAt Y m 3 ≠ center3 m * powerAt Y m 2 := by
  obtain ⟨v,h,e⟩ := pack_three a
  subst Y
  let x := v 0
  let y := v 1
  let z := v 2
  let f := weight m
  have ne : f x ≠ 0 := live_weight b (c _ (in_sites v 0))
  have s : f x + f y + f z = 0 := by
    rw [powerAt,three_sum h] at p
    simpa only [pow_zero,one_mul,← add_assoc] using p
  have r : x*f x + y*f y + z*f z = 0 := by
    rw [powerAt,three_sum h] at l
    simpa only [pow_one,← add_assoc] using l
  have d : powerAt (Sites v) m 2 ≠ 0 := by
    rw [powerAt,three_sum h,← add_assoc]
    exact weighted_ne h.1 h.2.1 ne s r
  refine ⟨d,?_⟩
  intro j
  have u : powerAt (Sites v) m 3 = (x+y+z)*powerAt (Sites v) m 2 := by
    unfold powerAt
    rw [three_sum h,three_sum h]
    change x^3*f x + (y^3*f y + z^3*f z) =
      (x+y+z)*(x^2*f x + (y^2*f y + z^2*f z))
    linear_combination x*y*z*s - (x*y+x*z+y*z)*r
  obtain ⟨g,k,vx,vy,vz⟩ := affine_weight m x y z (mul_right_cancel₀ d (u.symm.trans j))
  change f x = _ at vx
  change f y = _ at vy
  change f z = _ at vz
  rw [vx] at ne
  rw [vx,vy,vz] at s r
  exact no_affine h.1 ne s r

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
