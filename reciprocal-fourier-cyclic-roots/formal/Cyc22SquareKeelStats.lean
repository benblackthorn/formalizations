module

public import Cyc22SquareKeelLabels

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem literal_max (L : Shore) :
    Cover.labelMajority L =
      max (Cover.Moment.sheet L false).card (Cover.Moment.sheet L true).card := by
  change max (Cover.bitPart L 0).card (Cover.bitPart L 1).card =
    max (Cover.keySet L 0).card (Cover.keySet L 1).card
  rw [Cover.key_count, Cover.key_count]

theorem key_stats (L : Shore) :
    high L = Cover.labelMajority L ∧ shared L = Cover.labelDoubles L := by
  obtain ⟨b,X,Y,h,ord,_,x,_,z⟩ := original_bits L
  obtain ⟨u,v⟩ := layers h
  rw [literal_max, ← x, ← z]
  change X.card = _ ∧ (X ∩ Y).card =
    (Cover.Moment.sheet L false ∩ Cover.Moment.sheet L true).card
  cases b with
  | false =>
    change Cover.Moment.sheet L true = Y at v
    rw [u,v,max_eq_left ord]
    exact ⟨rfl,rfl⟩
  | true =>
    change Cover.Moment.sheet L false = Y at v
    rw [u,v,max_eq_right ord,Finset.inter_comm Y X]
    exact ⟨rfl,rfl⟩

end Keel

end Regular

end Grading

end Cyc22.Rect
