module

public import Cyc22PaleyEightNoSpareRepeatOrderFour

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

/-- The three transformed frequencies outside the five-site layer,
and the three genuinely missing frequencies. -/
structure Edges (e m : CentralFold.TripleJets.Labels) : Prop where
  clean : Clean e
  spare : Clean m
  live : ∀ x ∈ Sites e, x ≠ 0 ∧ x ∉ Sites m

variable {e m : CentralFold.TripleJets.Labels} {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}

theorem Fixed.edges (f : Fixed q X C D A B) :
    ∃ e m, Edges e m ∧ Sites e = outer C D ∧ Sites m = holes C D := by
  obtain ⟨e,i,j⟩ := pack_three f.outer_size
  obtain ⟨m,a,b⟩ := pack_three f.missing_size
  refine ⟨e,m,⟨i,a,?_⟩,j,b⟩
  rw [j,b]
  exact fun _ g => f.away g

theorem Edges.pivot (g : Edges e m)
    (p : powerAt (Sites e) m 1 = 0) (r : powerAt (Sites e) m 2 = 0) :
    powerAt (Sites e) m 3 ≠ 0 ∧
      powerAt (Sites e) m 4 = center3 e * powerAt (Sites e) m 3 := by
  have h := g.live _ (in_sites e 0)
  have n := mul_ne_zero h.1 (live_weight g.spare h.2)
  rw [powerAt,three_sum g.clean] at p r
  have a := g.clean
  have u : (e 0)^2*(e 0*weight m (e 0)) + (e 1)^2*(e 1*weight m (e 1)) +
      (e 2)^2*(e 2*weight m (e 2)) ≠ 0 :=
    weighted_ne (b := e 1*weight m (e 1)) (c := e 2*weight m (e 2))
      a.1 a.2.1 n (by linear_combination p) (by linear_combination r)
  constructor
  · rw [powerAt,three_sum g.clean]
    intro k
    exact u (by linear_combination k)
  unfold powerAt center3
  rw [three_sum g.clean,three_sum g.clean]
  linear_combination (e 0*e 1*e 2)*p - (e 0*e 1 + e 0*e 2 + e 1*e 2)*r

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
