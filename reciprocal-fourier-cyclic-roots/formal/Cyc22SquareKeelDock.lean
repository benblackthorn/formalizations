module

public import Cyc22SquareKeelTrineTwo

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

/-- Choice of zero, one or two further keys in a dock. -/
inductive Tail where
  | clean
  | one (w : Key)
  | both (w t : Key)

/-- Key set with two distinguished holes and an optional tail. -/
structure Dock where
  /-- Key set defining the burst functions in a dock. -/
  N : Finset Key
  /-- First distinguished hole in the dock. -/
  i : Key
  /-- Second distinguished hole in the dock. -/
  j : Key
  /-- Additional key data specifying the intersection and remaining holes. -/
  tail : Tail

/-- Additional holes specified by a clean, single or double tail. -/
@[expose] def Tail.free : Tail → Finset Key
  | .clean => ∅
  | .one w => {w}
  | .both w t => {w,t}

/-- Intersection prescribed by the number of tail keys. -/
@[expose] def Tail.cross : Tail → Finset Key
  | .clean => ∅
  | .one _ => {0}
  | .both _ _ => Pair.Y

/-- Distinctness of the two tail entries when both are present. -/
@[expose] def Tail.good : Tail → Prop
  | .both w t => w≠t
  | _ => True

/-- Separation and intersection conditions relating a dock to the second key set. -/
@[expose] def Dock.fits (D : Dock) (M : Finset Key) : Prop :=
  D.i≠D.j ∧ D.i∉D.tail.free ∧ D.j∉D.tail.free ∧ D.tail.good ∧
    (M∪D.N)ᶜ=insert D.i (insert D.j D.tail.free) ∧ M∩D.N=D.tail.cross

section
variable {K : Type} [CommRing K]

/-- First comparison function selected by the dock tail and the ordered triple. -/
@[expose] def laneA (f : Key → K) (D : Dock) (R : Harbor.Trine) (t : Key) : K :=
  match D.tail with
  | .clean => burst f D.N R.a t
  | .one _ => burst f D.N R.a t - burst f D.N R.c t
  | .both w _ => f (-t*w)

/-- Second comparison function selected by the dock tail and the ordered triple. -/
@[expose] def laneB (f : Key → K) (D : Dock) (R : Harbor.Trine) (t : Key) : K :=
  match D.tail with
  | .clean => burst f D.N R.b t
  | .one _ => burst f D.N R.b t - burst f D.N R.c t
  | .both _ w => f (-t*w)

/-- Third comparison function selected by the dock tail and the ordered triple. -/
@[expose] def laneC (f : Key → K) (D : Dock) (R : Harbor.Trine) (t : Key) : K :=
  match D.tail with
  | .clean => burst f D.N R.c t
  | .one w => f (-t*w)
  | .both _ _ => chordColumn f D.N R t

/-- Five-position test using two character columns and the three comparison functions. -/
@[expose] def trueFive (f : Key → K) (D : Dock) (R : Harbor.Trine) (Z : FiveSlots) : K :=
  signed5 (fun z => f (-z*D.i)) (fun z => f (-z*D.j))
    (laneA f D R) (laneB f D R) (laneC f D R) Z
end

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
