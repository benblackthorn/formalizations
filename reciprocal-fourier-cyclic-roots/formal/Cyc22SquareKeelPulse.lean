module

public import Cyc22SquareKeelProfile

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- A calibrated character f with f(0)=1. -/
structure Wave {R : Type} [CommRing R] (f : Key → R) : Prop where
  one : f 0=1
  add : ∀ x y, f (x+y)=f x*f y

/-- Doubled sum over scaled differences with a diagonal correction of eleven. -/
@[expose] def burst {R : Type} [CommRing R] (f : Key → R) (N : Finset Key) (y z : Key) :=
  2*(∑ t∈N, f ((y-z)*t)) - if z=y then 11 else 0

/-- First profile column with the second burst subtracted in the joint case. -/
@[expose] def limbs {R : Type} [CommRing R] (f : Key → R) (P : Profile) (z : Key) :=
  if P.joint then burst f P.N 1 z-burst f P.N 10 z else burst f P.N 1 z

/-- Second profile column given by the extra hole or the burst at ten. -/
@[expose] def rest {R : Type} [CommRing R] (f : Key → R) (P : Profile) (z : Key) :=
  if P.joint then f (-z*P.w) else burst f P.N 10 z

/-- Four-position test on character columns and the two profile columns. -/
@[expose] def evaluate {R : Type} [CommRing R] (f : Key → R) (P : Profile) (Z : FourSet) :=
  test (fun z => f (-z*P.i)) (fun z => f (-z*P.j))
    (limbs f P) (rest f P) Z.a Z.b Z.c Z.d

theorem original_wave {q : ℂ} (hq : IsPrimitiveRoot q 22) : Wave (W q) :=
  ⟨W_zero q,Shared93.W_add hq⟩

theorem original_burst (q : ℂ) (N : Finset Key) (y : Key) :
    burst (W q) N y = spike q N y := by
  funext z
  exact (original_spike q N y z).symm

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
