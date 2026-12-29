module

public import Cyc22RestCharacter
public import Cyc22PaleyEightNoSpareFourSlopeEnd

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

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {m : CentralFold.TripleJets.Labels}

theorem Normal.no_flat (f : Normal X Y C D) (h : Holds q X Y C D)
    (hm : Clean m) (e : Sites m = missing X Y) :
    tot X = 1 ∧ Sloped X Y ∧ powerAt Y m 2 ≠ 0 :=
  (row_split f h hm e).resolve_left (not_flat f hm e)

theorem Normal.row_roots (f : Normal X Y C D) (h : Holds q X Y C D)
    (hm : Clean m) (e : Sites m = missing X Y) :
    tot X = 1 ∧ middle m = -1 ∧ base m = 0 ∧
      FourRoots X 1 1 (-1) 1 ∧ FourRoots Y (-1) 1 1 1 := by
  obtain ⟨a,⟨b,c,d,l,r⟩,_⟩ := f.no_flat h hm e
  have z := slope_terms (full_product f hm e l r)
  have i := z.zero_constant
  subst c
  have v : base m = 0 := by simpa [s₅] using z.eighth
  obtain ⟨j,rfl,rfl⟩ := z.tail.one (power_of_split (f.center hm e) hm v)
  refine ⟨a,?_,v,?_,?_⟩
  · linear_combination -j
  · simpa only [sub_zero,add_zero] using l
  simpa only [sub_zero] using r

/-- The two complementary ordered quartets. At this point these are
field identities for the two root polynomials, not a numerical test
for which physical mask is positive. -/
abbrev leftSet : Keys := {2,6,7,8}
/-- Fixed right-hand row residues three, four, five and nine. -/
abbrev rightSet : Keys := {3,4,5,9}
/-- Three missing sites at zero and the two unit residues. -/
abbrev absent :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed.less

theorem left_poly (x : F) :
    x ∈ leftSet ↔ cut4 1 1 (-1) 1 x = 0 := by
  have t : cut4 1 1 (-1) 1 x = (x-2)*(x-6)*(x-7)*(x-8) := by
    unfold cut4
    linear_combination (2*x^3-17*x^2+57*x-61)*(by decide : (11:F) = 0)
  rw [t]
  simp only [leftSet,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc]

theorem right_poly (x : F) :
    x ∈ rightSet ↔ cut4 (-1) 1 1 1 x = 0 := by
  have t : cut4 (-1) 1 1 1 x = (x-3)*(x-4)*(x-5)*(x-9) := by
    unfold cut4
    linear_combination (2*x^3-14*x^2+44*x-49)*(by decide : (11:F) = 0)
  rw [t]
  simp only [rightSet,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc]

theorem Normal.rows (f : Normal X Y C D) (h : Holds q X Y C D) :
    X = leftSet ∧ Y = rightSet := by
  obtain ⟨m,hm,e⟩ := pack_three f.toFrame.omitted
  obtain ⟨_,_,_,a,b⟩ := f.row_roots h hm e
  exact ⟨Finset.ext fun x => (a x).trans (left_poly x).symm,
    Finset.ext fun x => (b x).trans (right_poly x).symm⟩

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
