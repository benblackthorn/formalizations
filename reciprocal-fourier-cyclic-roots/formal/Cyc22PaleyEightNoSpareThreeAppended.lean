module

public import Cyc22PaleyEightNoSpareThreeOrientation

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

namespace ThreeCut

open FiveCut FourCut

/-- A cubic product on the three actual common labels. We multiply
by eight before substituting the center; no division by the prime. -/
theorem third_product {m : CentralFold.TripleJets.Labels} (h : center3 m = 0) (v : F) :
    8*(datum (border m v)).u = 3*((v+2*m 0)*(v+2*m 1)*(v+2*m 2)) := by
  have c : mean (border m v) = v/4 := by rw [Seven.Exterior.mean,mass_border,h,zero_add]
  simp only [centered,c,Fin.sum_univ_four]
  change 8*((m 0-v/4)^3+(m 1-v/4)^3+(m 2-v/4)^3+(v-v/4)^3) = _
  have e : m 2 = -(m 0+m 1) := eq_neg_of_add_eq_zero_right h
  rw [e]
  generalize ht : v/4 = t
  have u : v = 4*t := by rw [← ht,mul_div_cancel₀ _ (by decide : (4:F) ≠ 0)]
  rw [u]
  ring

/-- Image of the selected keys under multiplication by negative two. -/
abbrev mirror (D : Keys) := D.image fun r => -2*r

theorem mirrored {m : CentralFold.TripleJets.Labels} (h : center3 m = 0) {v : F}
    (z : (datum (border m v)).u = 0) : v ∈ mirror (Sites m) := by
  have e := third_product h v
  rw [z,mul_zero] at e
  have t := (mul_eq_zero.mp e.symm).resolve_left (by decide : (3:F) ≠ 0)
  rw [mirror,Finset.mem_image]
  rcases mul_eq_zero.mp t with l | r
  · rcases mul_eq_zero.mp l with a | b
    · exact ⟨m 0,in_sites m 0,by linear_combination -a⟩
    exact ⟨m 1,in_sites m 1,by linear_combination -b⟩
  exact ⟨m 2,in_sites m 2,by linear_combination -r⟩

variable {X Y C D : Keys} {x y : Quartet} {m : CentralFold.TripleJets.Labels}

theorem Ready.mirrors (k : Ready X Y C D) (f : Observed X Y C D x y m) :
    C \ D = mirror D := by
  have a := triple_zero f.clean (show tot (Sites m) = 0 by rw [f.shared,k.d0])
  apply Finset.eq_of_subset_of_card_le
  · intro v h
    have t := mirrored a (k.vanish f h)
    rwa [f.shared] at t
  rw [k.toPanels.extra]
  exact Finset.card_image_le.trans k.d.le

theorem Ready.avoid_zero (k : Ready X Y C D) (f : Observed X Y C D x y m) :
    (0:F) ∉ D := by
  intro z
  have h : (0:F) ∈ C \ D := by
    rw [k.mirrors f,mirror,Finset.mem_image]
    exact ⟨0,z,mul_zero _⟩
  exact (Finset.mem_sdiff.mp h).2 z

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
