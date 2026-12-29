module

public import Cyc22SquareKeelTrioReturn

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

/-- Five ordered slots for evaluating the signed determinant expression. -/
structure FiveSlots where
  /-- First key in the five-slot determinant test. -/
  i : Key
  /-- Second key in the five-slot determinant test. -/
  j : Key
  /-- Third key in the five-slot determinant test. -/
  k : Key
  /-- Fourth key in the five-slot determinant test. -/
  l : Key
  /-- Fifth key in the five-slot determinant test. -/
  m : Key

instance : DecidableEq FiveSlots := fun x y =>
  decidable_of_iff (x.i = y.i ∧ x.j = y.j ∧ x.k = y.k ∧ x.l = y.l ∧ x.m = y.m) (by
    constructor
    · cases x
      cases y
      simp
    · rintro rfl
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩)

/-- Set of the five slots used for the determinant test. -/
@[expose] def FiveSlots.keys (Z : FiveSlots) : Finset Key := {Z.i,Z.j,Z.k,Z.l,Z.m}

/-- Strictly increasing natural representatives of the five slots. -/
@[expose] def rising (Z : FiveSlots) : Prop :=
  Z.i.val<Z.j.val ∧ Z.j.val<Z.k.val ∧ Z.k.val<Z.l.val ∧ Z.l.val<Z.m.val

instance (Z : FiveSlots) : Decidable (rising Z) := by unfold rising; infer_instance

/-- Nested three-column determinant test eliminating two columns at the first slots. -/
@[expose] def signed5 {R : Type} [CommRing R] (U V F G H : Key → R) (Z : FiveSlots) : R :=
  leg (leg U V F Z.i Z.j) (leg U V G Z.i Z.j) (leg U V H Z.i Z.j) Z.k Z.l Z.m

/-- Dependence on the five slots with a nonzero coefficient among the final three. -/
@[expose] def strikes (U V F G H : Key → ℂ) (Z : FiveSlots) : Prop :=
  ∃ u v x y z : ℂ, active x y z ∧
    ∀ t∈Z.keys,u*U t + v*V t + line3 F G H x y z t=0

theorem stripe (U V F G H : Key → ℂ) (a b t : Key) (x y z : ℂ) :
    leg U V (line3 F G H x y z) a b t =
      line3 (leg U V F a b) (leg U V G a b) (leg U V H a b) x y z t := by
  unfold line3 leg
  ring

theorem waive (U V F : Key → ℂ) (a b t : Key) (u v : ℂ)
    (h : u*U a+v*V a+F a=0) (k : u*U b+v*V b+F b=0)
    (l : u*U t+v*V t+F t=0) : leg U V F a b t=0 := by
  simpa using drop_free U V F F a b t u v 1 0
    (by simpa using h) (by simpa using k) (by simpa using l)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
