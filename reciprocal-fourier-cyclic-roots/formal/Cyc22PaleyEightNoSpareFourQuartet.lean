module

public import Cyc22PaleyBandEightHighCubic
public import Cyc22PaleyEightNoSpareFourFrequencyTest

import Mathlib.Data.ZMod.Basic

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

namespace FourCut

open FiveCut

/-- The four omitted frequency keys, not the seven prescribed zeros. -/
abbrev holes (r : F) : Keys := {3*r,-(3*r),5*r,-(5*r)}
/-- Signed pair of marks at the chosen radius. -/
abbrev marks :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.SevenSix.dyad

theorem hole_poly (x d : F) :
    x ∈ holes d ↔ x^4-d^2*x^2+5*d^4 = 0 := by
  have g : x^4-d^2*x^2+5*d^4 =
      (x-3*d)*(x- -(3*d))*(x-5*d)*(x- -(5*d)) := by
    linear_combination (3*d^2*x^2-20*d^4)*(by decide : (11:F) = 0)
  rw [g]
  simp only [holes,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,
    or_assoc]

theorem slot_membership (t : Quartet) (x : F) :
    x ∈ positions t ↔ (∏ i, (x-slots t i)) = 0 := by
  have a := slots_cover t
  unfold Indexed at a
  rw [← a,Finset.mem_image,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨i,h,sub_self _⟩
  rintro ⟨i,h,b⟩
  exact ⟨i,h,(sub_eq_zero.mp b).symm⟩

theorem profile_read {t : Quartet} (h : mean (slots t) = 0) :
    FiveCut.profile t = (moments (slots t)).reverse := by
  have z : centered (slots t) = slots t := by
    funext i
    rw [centered,h,sub_zero]
  rw [FiveCut.profile,opposite_slots,datum_neg,datum,z]

theorem exact_holes {t : Quartet} {d : F} (h : mass (slots t) = 0)
    (k : (FiveCut.profile t).q = 2*d^2) (l : (FiveCut.profile t).u = 0)
    (m : (FiveCut.profile t).e = 5*d^4) : positions t = holes d := by
  have a := profile_read (t := t) (by rw [Seven.Exterior.mean,h,zero_div])
  rw [a] at k l m
  change (moments (slots t)).q = 2*d^2 at k
  change -(moments (slots t)).u = 0 at l
  change (moments (slots t)).e = 5*d^4 at m
  ext x
  rw [slot_membership,← centered_equation h,hole_poly,alpha,beta,k,neg_eq_zero.mp l,
    m,mul_div_cancel_left₀ _ (by decide : (2:F) ≠ 0),zero_div,zero_mul,sub_zero]

theorem Normal.freqs {q : C22ProjectiveRoot} {X Y C D : Keys}
    (f : Normal X Y C D) (h : Holds q X Y C D) :
    ∃ d : F, d ≠ 0 ∧ Cᶜ = holes d ∧ D = marks d := by
  obtain ⟨t,ht,e⟩ := quartet f.toFrame.freq
  obtain ⟨d,ne,v,k,l,m⟩ := f.both_marks h ht e
  have i : Indexed (slots t) Cᶜ := by rw [← e]; exact slots_cover t
  have a : mass (slots t) = 0 := (i.mass_eq f.toFrame.freq).trans f.w0
  exact ⟨d,ne,e.symm.trans (exact_holes a k l m),v⟩

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
