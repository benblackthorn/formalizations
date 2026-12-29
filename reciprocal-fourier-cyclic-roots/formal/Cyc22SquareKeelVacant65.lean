module

public import Cyc22SquareKeelSurplus65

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

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- The indexed four-element subset of seven positions, in increasing order. -/
@[expose] def holesAt (j : Fin 35) : Fin 7 × Fin 7 × Fin 7 × Fin 7 :=
  match j.val with
  | 0 => (0,1,2,3)
  | 1 => (0,1,2,4)
  | 2 => (0,1,2,5)
  | 3 => (0,1,2,6)
  | 4 => (0,1,3,4)
  | 5 => (0,1,3,5)
  | 6 => (0,1,3,6)
  | 7 => (0,1,4,5)
  | 8 => (0,1,4,6)
  | 9 => (0,1,5,6)
  | 10 => (0,2,3,4)
  | 11 => (0,2,3,5)
  | 12 => (0,2,3,6)
  | 13 => (0,2,4,5)
  | 14 => (0,2,4,6)
  | 15 => (0,2,5,6)
  | 16 => (0,3,4,5)
  | 17 => (0,3,4,6)
  | 18 => (0,3,5,6)
  | 19 => (0,4,5,6)
  | 20 => (1,2,3,4)
  | 21 => (1,2,3,5)
  | 22 => (1,2,3,6)
  | 23 => (1,2,4,5)
  | 24 => (1,2,4,6)
  | 25 => (1,2,5,6)
  | 26 => (1,3,4,5)
  | 27 => (1,3,4,6)
  | 28 => (1,3,5,6)
  | 29 => (1,4,5,6)
  | 30 => (2,3,4,5)
  | 31 => (2,3,4,6)
  | 32 => (2,3,5,6)
  | 33 => (2,4,5,6)
  | _ => (3,4,5,6)

theorem holesAt_covers : ∀ i j k l : Fin 7,
    i.val<j.val → j.val<k.val → k.val<l.val →
    ∃ u,holesAt u=(i,j,k,l) := by
  have c : ∀ x : Fin 7,x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  intro i
  rcases c i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Adjoin the four holes indexed by j to the pair indexed by i. -/
@[expose] def twinsAt (i : Fin 36) (j : Fin 35) : Twin :=
  ⟨(extraPair i).1,(extraPair i).2,
    ⟨spare i (holesAt j).1,spare i (holesAt j).2.1,
      spare i (holesAt j).2.2.1,spare i (holesAt j).2.2.2⟩⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
