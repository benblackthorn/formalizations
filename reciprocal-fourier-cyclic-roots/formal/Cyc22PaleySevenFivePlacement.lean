module

public import Cyc22PaleySevenFiveNewton
public import Cyc22PaleySevenFiveTargetH
public import Cyc22PaleySevenFiveTargetM
public import Cyc22PaleySevenFiveExclude4
public import Cyc22PaleySevenFiveExclude5

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {q : C22ProjectiveRoot} {R P N : Keys} {U V : Shore}

/-- Exhaustion is on the two physical ordered columns (including
the repeated centre), not on *unordered* sign pairs. -/
theorem reduce_location (hr : R.card = 5) (f : Located q R P N) :
    R = cross ∧ ∃ (b : Bool) (z l : F), l ≠ 0 ∧ P = red b z l ∧ N = blue b z l := by
  have h0 := moment_zero hr
  rcases f with ⟨b,z,l,g,L,hl,hg,hp,hn,w⟩ | ⟨g,L,hg,w⟩
  · refine ⟨exact_cross hr ?_,b,z,l,hl,hp,hn⟩
    have k := board_rep q g R
    rcases w with e | e
    · exact targetH _ h0 (k.free.lost hg (e.free_zero hr))
    exact targetM _ h0 ((k.westward 0).lost hg (e.zero_west hr))
  have k := board_rep q g R
  exfalso
  rcases w with e | e
  · exact exclude4 _ h0 ((k.both 4).lost hg (e.zero_common hr))
      (k.four.lost hg (e.zero_four hr))
  exact exclude5 _ h0 ((k.both 5).lost hg (e.zero_common hr))
    (k.five.lost hg (e.zero_five hr))

theorem placements (p : (U,V) ∈ positiveSites q 7 8) (h : majority U = 5) :
    ∃ (b : Bool) (y : F) (i : Fin 5) (c : Bool) (z l : F), l ≠ 0 ∧
      U = slot b (liftRows y (fourRay i) cross) (SixField.shorter y (fourRay i)) ∧
      V = pack (red c z l) (blue c z l) := by
  obtain ⟨b,y,i,R,hr,hu,f⟩ := (enter p h).transport
  obtain ⟨rfl,c,z,l,hl,he,ho⟩ := reduce_location hr f
  refine ⟨b,y,i,c,z,l,hl,hu,?_⟩
  rw [← he,← ho,pack_keys]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
