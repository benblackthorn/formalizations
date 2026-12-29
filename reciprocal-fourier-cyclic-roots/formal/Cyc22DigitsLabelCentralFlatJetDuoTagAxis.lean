module

public import Cyc22DigitsLabelCentralFlatJetDuoTagOverlap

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

theorem ninth_shape {U : F} (hu : Shape 9 U) : U = 5 ∨ U = -5 := by
  have hn : U ≠ 0 := fun h => (by decide : (9 : F)^5 ≠ -1) (hu.2.1.mp h)
  have hs : (U-5)*(U+5) = 0 := by
    rw [show (U-5)*(U+5) = U^2-5^2 by ring,hu.2.2 hn]; decide
  rcases mul_eq_zero.mp hs with h|h
  · exact .inl (sub_eq_zero.mp h)
  exact .inr (eq_neg_of_add_eq_zero_left h)

theorem sixth_shape {U : F} (hu : Shape 6 U) : U = 0 :=
  hu.2.1.mpr (by decide)

theorem Anchor.first_axis (hx : X.Anchor) (q : C22ProjectiveRoot) (ha : X.topTwo = 8)
    (hc : X.gapSum^2 = 0) : ∃ w, Same X (axial w) := by
  have hj := hx.jets ha hc
  have hl := hx.col_zero ha hc
  rw [show (10 : F)-8 = 2 by decide] at hj hl
  have hy := shape hx.clean.1
  rcases axial_read hj (shape hx.clean.2.1) with ⟨e,f,g⟩|⟨e,f,g⟩
  · rw [e] at hy
    rcases ninth_shape hy with d|d
    · have hh := tag_lift (X := X) ⟨hx.unit,⟨e,f,d,g⟩,hl⟩ tag_overlap.1
      exact False.elim (overlap_false ((hh.silent q hx.clean overlap_clean).mp hx.quiet))
    exact ⟨0,tag_lift ⟨hx.unit,⟨e,f,d,g⟩,hl⟩ tag_axial.1⟩
  rw [e] at hy
  exact ⟨1,tag_lift ⟨hx.unit,⟨e,f,sixth_shape hy,g⟩,hl⟩ tag_axial.2.1⟩

theorem Anchor.last_axis (hx : X.Anchor) (q : C22ProjectiveRoot) (ha : X.topTwo = 2)
    (hc : X.gapSum^2 = 0) : ∃ w, Same X (axial w) := by
  have hj := hx.jets ha hc
  have hl := hx.col_zero ha hc
  rw [show (10 : F)-2 = 8 by decide] at hj hl
  have ht := shape hx.clean.2.1
  rcases axial_flipped hj (shape hx.clean.1) with ⟨e,f,g⟩|⟨e,f,g⟩
  · rw [e] at ht
    rcases ninth_shape ht with d|d
    · exact ⟨2,tag_lift ⟨hx.unit,⟨f,e,g,d⟩,hl⟩ tag_axial.2.2.1⟩
    have hh := tag_lift (X := X) ⟨hx.unit,⟨f,e,g,d⟩,hl⟩ tag_overlap.2
    exact False.elim (reflected_false q ((hh.silent q hx.clean reflected_clean).mp hx.quiet))
  rw [e] at ht
  exact ⟨3,tag_lift ⟨hx.unit,⟨f,e,g,sixth_shape ht⟩,hl⟩ tag_axial.2.2.2⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
