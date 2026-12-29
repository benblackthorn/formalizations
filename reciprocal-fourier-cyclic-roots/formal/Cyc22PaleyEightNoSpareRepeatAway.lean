module

public import Cyc22PaleyEightNoSpareRepeatTriple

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

namespace Repeated

open FiveCut FourCut

variable {e m : CentralFold.TripleJets.Labels}

theorem Edges.distinct_totals (g : Edges e m) (l : center3 m = 0)
    (v : center3 e = 0) (p : powerAt (Sites e) m 1 = 0)
    (r : powerAt (Sites e) m 2 = 0) : False := by
  obtain ⟨a,b,u,w,z⟩ := affine_weight m (e 0) (e 1) (e 2) (v.trans l.symm)
  have h := g.live _ (in_sites e 0)
  have n := live_weight g.spare h.2
  rw [powerAt,three_sum g.clean,u,w,z] at p r
  rw [u] at n
  have t := three_not_pure v g.clean
  have s : (e 0)^2+(e 1)^2+(e 2)^2 ≠ 0 := by
    intro k
    apply t
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    unfold middle
    unfold center3 at v
    linear_combination (e 0+e 1+e 2)*v - k
  have i : a = 0 := by
    apply mul_left_cancel₀ s
    unfold center3 at v
    linear_combination p - b*v
  have j : b = 0 := by
    apply mul_left_cancel₀ s
    linear_combination r - ((e 0)^3+(e 1)^3+(e 2)^3)*i
  exact n (by rw [i,j,zero_mul,add_zero])

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
