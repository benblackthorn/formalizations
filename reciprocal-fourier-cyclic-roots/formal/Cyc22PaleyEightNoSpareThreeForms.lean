module

public import Cyc22PaleyEightNoSpareThreeAppended
public import Cyc22PaleyEightNoSpareThreeOrbit

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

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

open SevenOne.Balanced

/-- The short and long layers, with the three double sites retained. -/
abbrev T : Keys := {-1,-3,4}
/-- Union of the original keys and their negative double. -/
abbrev W : Keys := T ∪ mirror T

theorem mirror_scale (l : F) (A : Keys) :
    mirror (band 0 l A) = band 0 l (mirror A) := by
  simp only [mirror,band,Finset.image_image,Function.comp_def,zero_add]
  have h : (fun x : F => -2*(l*x)) = (fun x => l*(-2*x)) := by
    funext i
    ring
  rw [h]

variable {X Y C D : Keys} {x y : Quartet} {m : CentralFold.TripleJets.Labels}

theorem Ready.frequencies (k : Ready X Y C D) (f : Observed X Y C D x y m) :
    ∃ l : F, l ≠ 0 ∧ C = band 0 l W ∧ D = band 0 l T := by
  obtain ⟨l,n,h⟩ := triple_orbit k.d k.d0 (k.avoid_zero f)
  change D = band 0 l T at h
  refine ⟨l,n,?_,h⟩
  have u : C = D ∪ (C \ D) := by
    ext v
    rw [Finset.mem_union,Finset.mem_sdiff]
    by_cases a : v ∈ D
    · exact iff_of_true (k.sub a) (Or.inl a)
    exact ⟨fun g => Or.inr ⟨g,a⟩,fun b => (b.resolve_left a).1⟩
  rw [u,k.mirrors f,h,mirror_scale]
  simp only [W,band,Finset.image_union]

theorem shape_only {q : C22ProjectiveRoot} (k : Ready X Y C D) (h : Holds q X Y C D) :
    Order X Y ∧ ∃ l : F, l ≠ 0 ∧ C = band 0 l W ∧ D = band 0 l T := by
  obtain ⟨x,y,m,f⟩ := k.toPanels.observe h
  exact ⟨(k.orientation f).1,k.frequencies f⟩

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
