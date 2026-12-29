module

public import Cyc22PaleyBandEightHighMirror

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → beam

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

/-- A secant of the two even coordinate values. Its coefficient on
the original minority pair is nonzero, including at arbitrary h,d. -/
theorem mirror_circuit (q : C22ProjectiveRoot) {h d : F}
    (hh : h ≠ 0) (hd : d ≠ 0) (p : Panel) (hs : p.total = 0) (he : qb p = 0) :
    Circuit q p.points (triple h) (dyad d) := by
  obtain ⟨a,b,ha,hb,hp⟩ := pair_split p hs he
  let x := evenPart q h
  let y := evenPart q d
  let A := x b*y a - x a*y b
  let B := y b - y a
  let E := x a - x b
  have hn : E ≠ 0 := sub_ne_zero.mpr (even_ne q hh ha hb)
  refine complete hh hd A B B E hn ?_
  intro t ht
  have hw : A + B*x t + E*y t = 0 := by
    dsimp only [A,B,E,x,y]
    rcases hp t ht with h|h|h|h <;> rw [h] <;> try simp only [even_neg]
    all_goals ring
  change A + B*beam q h t + B*beam q (-h) t + E*y t = 0
  rw [add_assoc A,← mul_add]
  exact hw

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
