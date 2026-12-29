module

public import Cyc22DigitsLabelCentralFlatJetDuoTagUnique

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

variable {I : Type} [Fintype I] {p : Masks} {s a r d : F}

/-- Image of the permitted alphabet in the mask pairs. -/
def painted (base : I → DuoPlate) (e : Bool) :=
  (alphabet I e).image (draw base)

attribute [local irreducible] painted

theorem painted_iff (base : I → DuoPlate) (e : Bool) (p : Masks) :
    p ∈ painted base e ↔ placements base e p := by
  rw [painted,Finset.mem_image]
  constructor
  · rintro ⟨⟨w,b,c,⟨s,a⟩,r,d⟩,hm,he⟩
    obtain ⟨ha,hd⟩ := word_mem.mp hm
    exact ⟨w,b,c,s,a,r,d,ha,hd,he⟩
  rintro ⟨w,b,c,s,a,r,d,ha,hd,he⟩
  exact ⟨(w,b,c,(s,a),(r,d)),word_mem.mpr ⟨ha,hd⟩,he⟩

/-- Painted mask pairs from the axial basis configurations. -/
abbrev axialPairs := painted axial true
/-- Painted mask pairs from the oblique basis configurations. -/
abbrev obliquePairs := painted oblique false

theorem shifted_apart : Disjoint axialPairs obliquePairs := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨w,b,c,s,a,r,d,ha,hd,he⟩ := (painted_iff axial true p).mp hp
  obtain ⟨z,i,j,S,A,R,D,hA,hD,hf⟩ := (painted_iff oblique false p).mp hq
  have hg := unface (b := b) (c := c) (i := i) (j := j)
    ((axial_clean w).travel s ha r (tilt_ne hd))
    ((oblique_clean z).travel S hA R (tilt_ne hD)) (he.trans hf.symm)
  exact tags_separate ha (tilt_ne hd) hA (tilt_ne hD) hg.2.2

theorem shifted_placement (q : C22ProjectiveRoot) (hx : X.Cleanly)
    (hy : X.UnitMeans) (hc : X.ZeroWord) (he : X.Silent) (b c : Bool)
    (s : F) (ha : a ≠ 0) (r : F) (hd : d ≠ 0) :
    (X.travel s a r d).face b c ∈ shiftedPairs q := by
  refine mem_shifted.mpr ⟨placed_member q hx he hc.1 b c s ha r hd,?_⟩
  rw [common_face (hx.travel s ha r hd),travel_mean _ s ha r d,hy.1,hy.2]
  exact one_ne_zero

theorem shifted_image (q : C22ProjectiveRoot) : shiftedPairs q = axialPairs ∪ obliquePairs := by
  ext p
  rw [Finset.mem_union,painted_iff axial true,painted_iff oblique false]
  constructor
  · intro hp
    obtain ⟨hm,hh⟩ := mem_shifted.mp hp
    obtain ⟨X,b,c,hx,he,hc,rfl⟩ := four_in hm
    have hu := mt (common_face hx b c).mpr hh
    rcases shifted_cover q hx he hc hu with ⟨w,hw⟩|⟨w,s,a,r,d,ha,hd,hs⟩
    · obtain ⟨s,a,r,d,ha,hd,hs⟩ := axis_represent hw
      exact .inl ⟨w,b,c,s,a,r,d,ha,hd,(hs.place b c).symm⟩
    exact .inr ⟨w,b,c,s,a,r,d,ha,free_tilt.mpr hd,(hs.place b c).symm⟩
  rintro (⟨w,b,c,s,a,r,d,ha,hd,rfl⟩|⟨w,b,c,s,a,r,d,ha,hd,rfl⟩)
  · obtain ⟨hy,hc,_⟩ := axial_columns w
    exact shifted_placement q (axial_clean w) hy hc (axial_silent w) b c s ha r (tilt_ne hd)
  obtain ⟨hy,hc,_⟩ := oblique_columns w
  exact shifted_placement q (oblique_clean w) hy hc (oblique_silent w) b c s ha r (tilt_ne hd)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
