module

public import Cyc22DigitsLabelCentralFlatJetDuoTagAxis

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

theorem Anchor.first_slant (hx : X.Anchor) (ha : X.topTwo = 5) (hc : X.gapSum^2 = 1) :
    ∃ w, Covered X (oblique w) := by
  have hj := hx.jets ha hc
  have hl := hx.column ha
  rw [show (10 : F)-5 = 5 by decide] at hj hl
  have hg : X.gapSum^2 = 1^2 := hc.trans (by decide)
  rcases slant_off hj (shape hx.clean.1) (shape hx.clean.2.1) with h|h
  · exact ⟨0,tag_orbit tag_oblique.1 ⟨hx.unit,h,hl⟩ hg⟩
  exact ⟨1,tag_orbit tag_oblique.2.1 ⟨hx.unit,h,hl⟩ hg⟩

theorem Anchor.last_slant (hx : X.Anchor) (ha : X.topTwo = 5) (hc : X.gapSum^2 = 9) :
    ∃ w, Covered X (oblique w) := by
  have hj := hx.jets ha hc
  have hl := hx.column ha
  rw [show (10 : F)-5 = 5 by decide] at hj hl
  have hg : X.gapSum^2 = 3^2 := hc.trans (by decide)
  have h := slant_on hj (shape hx.clean.1) (shape hx.clean.2.1)
  exact ⟨2,tag_orbit tag_oblique.2.2 ⟨hx.unit,h,hl⟩ hg⟩

/-- At an anchor the axial tags already have the right
unordered pairs. Oblique tags may need column negation. -/
theorem Anchor.cover_tags (hx : X.Anchor) (q : C22ProjectiveRoot) :
    (∃ w, Same X (axial w)) ∨ (∃ w, Covered X (oblique w)) := by
  rcases hx.kinds with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
  · exact .inl (hx.first_axis q h j)
  · exact .inl (hx.last_axis q h j)
  · exact .inr (hx.first_slant h j)
  exact .inr (hx.last_slant h j)

theorem shifted_cover (q : C22ProjectiveRoot) (hx : X.Cleanly) (he : X.Silent)
    (hc : X.N.card = 3) (hm : mean X.t ≠ mean X.y) :
    (∃ w, Covered X (axial w)) ∨ (∃ w, Covered X (oblique w)) := by
  obtain ⟨Z,hz,hh⟩ := anchors hx he hc hm
  rcases hz.cover_tags q with ⟨w,hw⟩|⟨w,hw⟩
  · exact .inl ⟨w,hh.trans hw.cover⟩
  exact .inr ⟨w,hh.trans hw⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
