module

public import Cyc22PaleyEightNoSpareThreeReady

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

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

/-- Negated half of the centered second power sum of a quartet. -/
abbrev bAt (x : Quartet) := -alpha (datum (slots x))
/-- Negated third of the centered third power sum of a quartet. -/
abbrev cAt (x : Quartet) := -beta (datum (slots x))
/-- Product of the centered quartet coordinates. -/
abbrev dAt (x : Quartet) := (datum (slots x)).e

theorem row_factor {x : Quartet} (h : mass (slots x) = 0) :
    FourRoots (positions x) 0 (bAt x) (cAt x) (dAt x) := by
  have g : centered (slots x) = slots x := by
    funext i
    rw [centered,Seven.Exterior.mean,h,zero_div,sub_zero]
  intro z
  rw [slot_membership,← centered_equation h,cut4,bAt,cAt,dAt,datum,g]
  simp only [zero_mul,neg_mul,sub_eq_add_neg,neg_zero,add_zero]

variable {X Y C D : Keys} {x y : Quartet} {m t : CentralFold.TripleJets.Labels}

/-- The two real carriers determine these factors. No unknown
higher coefficients or extra rows occur in the root product. -/
theorem Observed.factors (f : Observed X Y C D x y m) (z : tot X = 0) :
    FourRoots X 0 (bAt x) (cAt x) (dAt x) ∧
    FourRoots Y 0 (bAt x) (cAt y) (dAt y) := by
  obtain ⟨h,e⟩ := f.equal z
  have a : bAt x = bAt y := by rw [bAt,bAt,alpha,alpha,e]
  constructor
  · rw [← f.first]
    exact row_factor (f.first_mass.trans z)
  rw [← f.second,a]
  exact row_factor (f.second_mass.trans h)

theorem Ready.product (k : Ready X Y C D) (f : Observed X Y C D x y m)
    (ht : Clean t) (e : Sites t = missing X Y) (z : F) :
    cut3 (middle t) (base t) z *
      (cut4 0 (bAt x) (cAt x) (dAt x) z * cut4 0 (bAt x) (cAt y) (dAt y) z) = 0 := by
  obtain ⟨a,b⟩ := f.factors k.x0
  by_cases u : z ∈ X ∪ Y
  · rcases Finset.mem_union.mp u with l | r
    · rw [(a z).mp l,zero_mul,mul_zero]
    rw [(b z).mp r,mul_zero,mul_zero]
  have h := k.omission_center (f.equal k.x0).1 ht e
  have p : z ∈ Sites t := by rw [e]; exact Finset.mem_compl.mpr u
  rw [(cubic_exact h z).mp p,zero_mul]

theorem Ready.pinned (k : Ready X Y C D) (f : Observed X Y C D x y m)
    (ht : Clean t) (e : Sites t = missing X Y) :
    middle t ≠ 0 ∧ 1 + middle t + base t = 0 := by
  have h := k.omission_center (f.equal k.x0).1 ht e
  have u := (cubic_exact h 1).mp (show (1:F) ∈ Sites t by rw [e]; exact k.miss)
  exact ⟨three_not_pure h ht,by simpa only [cut3,one_pow,mul_one] using u⟩

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
