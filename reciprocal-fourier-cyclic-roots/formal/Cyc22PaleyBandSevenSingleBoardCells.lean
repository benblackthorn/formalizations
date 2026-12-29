module

public import Cyc22PaleyBandSevenSingleHalfReadout

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Board

/-- Seven ordered cells over a common type. -/
structure Cells (R : Type) where
  /-- First coordinate of the seven-cell board. -/
  a : R
  /-- Second coordinate of the seven-cell board. -/
  b : R
  /-- Third coordinate of the seven-cell board. -/
  c : R
  /-- Fourth coordinate of the seven-cell board. -/
  d : R
  /-- Fifth coordinate of the seven-cell board. -/
  e : R
  /-- Sixth coordinate of the seven-cell board. -/
  f : R
  /-- Seventh coordinate of the seven-cell board. -/
  g : R

/-- Seven integer entries for a selection pattern. -/
abbrev Bits := Cells ℤ

theorem coordinates {R : Type} {u v : Cells R} :
    u = v ↔ u.a = v.a ∧ u.b = v.b ∧ u.c = v.c ∧ u.d = v.d ∧
      u.e = v.e ∧ u.f = v.f ∧ u.g = v.g := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases u
    cases v
    dsimp only
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

instance {R : Type} [DecidableEq R] : DecidableEq (Cells R) := fun u v =>
  decidable_of_iff
    (u.a = v.a ∧ u.b = v.b ∧ u.c = v.c ∧ u.d = v.d ∧
     u.e = v.e ∧ u.f = v.f ∧ u.g = v.g) coordinates.symm

/-- Integer constrained to the interval from zero to one. -/
abbrev UnitBit (k : ℤ) := 0 ≤ k ∧ k ≤ 1

/-- Requirement that all seven cells be zero or one. -/
abbrev Binary (m : Bits) :=
  UnitBit m.a ∧ UnitBit m.b ∧ UnitBit m.c ∧ UnitBit m.d ∧
    UnitBit m.e ∧ UnitBit m.f ∧ UnitBit m.g

/-- Sum of all seven board entries. -/
@[expose] def addUp (m : Bits) :=
  m.a + (m.b + (m.c + (m.d + (m.e + (m.f + m.g)))))

/-- Coordinate dot product of two seven-cell boards. -/
@[expose] def dot (m u : Bits) :=
  m.a*u.a + (m.b*u.b + (m.c*u.c + (m.d*u.d + (m.e*u.e + (m.f*u.f + m.g*u.g)))))

/-- Columns grouped by formal slope. Repeated coefficients remain
distinct coordinates, even within one group of flat entries. -/
@[expose] def constants : Parity.Kind → Bits
  | .straight => ⟨1,1,2,0,-1,-2,-1⟩
  | .gap => ⟨1,1,1,-1,-1,0,-1⟩
  | .fifth => ⟨1,-1,2,1,-1,0,-2⟩
  | .sixth => ⟨-1,-4,5,2,2,-3,-1⟩

/-- Seven slope coefficients corresponding to the frame kind. -/
@[expose] def slopes : Parity.Kind → Bits
  | .straight => ⟨0,0,0,1,1,-1,-1⟩
  | .gap => ⟨0,0,0,0,0,1,-1⟩
  | .fifth => ⟨0,0,0,1,1,-1,-1⟩
  | .sixth => ⟨-3,-2,0,1,1,1,2⟩

/-- Binary selection of two or three cells annihilating both coefficient vectors. -/
abbrev Paid (t : Parity.Kind) (m : Bits) :=
  Binary m ∧ (addUp m = 2 ∨ addUp m = 3) ∧ dot m (constants t) = 0 ∧ dot m (slopes t) = 0

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
