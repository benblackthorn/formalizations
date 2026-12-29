module

public import Cyc22SquareKeelSevenSix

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

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

/-- A common short key is translated to zero. The other three
keys form an unordered subset of the ten units. -/
@[expose] def reed (i : Fin 12) : FourSet :=
  match i.val with
  | 0 => ⟨0,1,2,3⟩
  | 1 => ⟨0,1,2,4⟩
  | 2 => ⟨0,1,2,5⟩
  | 3 => ⟨0,1,2,7⟩
  | 4 => ⟨0,1,2,8⟩
  | 5 => ⟨0,1,2,9⟩
  | 6 => ⟨0,1,2,10⟩
  | 7 => ⟨0,1,3,4⟩
  | 8 => ⟨0,1,3,5⟩
  | 9 => ⟨0,1,3,8⟩
  | 10 => ⟨0,1,3,10⟩
  | _ => ⟨0,1,5,7⟩

theorem reed_sorted : ∀ i,ascending (reed i) := by decide

/-- Dilation of the indexed four-node set by a nonzero residue. -/
@[expose] def blown (i : Fin 12) (j : Fin 10) : Finset Key :=
  travel (fullMap (false,0,j)) (reed i).keys

/-- Affine key with unit slope and the supplied translation. -/
@[expose] def shift (h : Key) : Code := (h,⟨1,one_ne_zero⟩)

theorem project (x : FullFrame) (i : Fin 12) :
    travel (fullMap x) (reed i).keys=travel (shift x.2.1) (blown i x.2.2) := by
  have h : moveKey (shift x.2.1) ∘ moveKey (fullMap (false,0,x.2.2)) =
      moveKey (fullMap x) := by
    funext u
    simp [moveKey,shift,fullMap]
  unfold blown travel
  rw [Finset.image_image,h]

theorem reed_cases : ∀ i : Fin 12, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨
  i=10 ∨ i=11 := by decide

/-- Realization of each increasing four-set starting at zero by a listed dilation. -/
abbrev reach (a : Key) :=
  ∀ b c : Key,a≠0 → a.val<b.val → b.val<c.val →
    ∃ i j,blown i j={0,a,b,c}

/-- Uniqueness of the two indices representing a dilated four-set. -/
abbrev rigid (i : Fin 12) :=
  ∀ j k r,blown i j=blown k r → i=k ∧ j=r

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
