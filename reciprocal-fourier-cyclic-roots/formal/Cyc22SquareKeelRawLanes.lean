module

public import Cyc22SquareKeelTwin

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

/-- Difference of opposite translations of a coefficient array. -/
@[expose] def translatePair (a b : Key) (c : Coeff) :=
  rotate (a-b) c - rotate (b-a) c

/-- Cyclic sum of opposite translations applied to the three burst arrays. -/
@[expose] def chordRaw (N : Finset Key) (R : Harbor.Trine) (t : Key) :=
  translatePair R.b R.c (jetBurst N R.a t) +
  translatePair R.c R.a (jetBurst N R.b t) +
  translatePair R.a R.b (jetBurst N R.c t)

/-- First integer coefficient array for the dock comparison functions. -/
@[expose] def rawA (D : Dock) (R : Harbor.Trine) (t : Key) : Coeff :=
  match D.tail with
  | .clean => jetBurst D.N R.a t
  | .one _ => jetBurst D.N R.a t - jetBurst D.N R.c t
  | .both w _ => pulse (-t*w)

/-- Second integer coefficient array for the dock comparison functions. -/
@[expose] def rawB (D : Dock) (R : Harbor.Trine) (t : Key) : Coeff :=
  match D.tail with
  | .clean => jetBurst D.N R.b t
  | .one _ => jetBurst D.N R.b t - jetBurst D.N R.c t
  | .both _ w => pulse (-t*w)

/-- Third integer coefficient array for the dock comparison functions. -/
@[expose] def rawC (D : Dock) (R : Harbor.Trine) (t : Key) : Coeff :=
  match D.tail with
  | .clean => jetBurst D.N R.c t
  | .one w => pulse (-t*w)
  | .both _ _ => chordRaw D.N R t

/-- Two-column alternating product using cyclic convolution. -/
@[expose] def twiceWheel (U V : Key → Coeff) (a b : Key) :=
  times (U a) (V b) - times (U b) (V a)

/-- Three-column determinant formed with cyclic convolutions of integer arrays. -/
@[expose] def integral3 (U V F : Key → Coeff) (a b c : Key) : Coeff :=
  times (twiceWheel U V a b) (F c) +
  times (twiceWheel U V b c) (F a) +
  times (twiceWheel U V c a) (F b)

/-- Integer array of the nested five-position determinant test. -/
@[expose] def integral5 (D : Dock) (R : Harbor.Trine) (Z : FiveSlots) : Coeff :=
  integral3 (cycle D.i D.j (rawA D R) Z.i Z.j)
    (cycle D.i D.j (rawB D R) Z.i Z.j)
    (cycle D.i D.j (rawC D R) Z.i Z.j) Z.k Z.l Z.m

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
