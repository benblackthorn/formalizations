module

public import Cyc22SevenZeroSplit
public import Cyc22PaleyEightNoSpareThreeLift
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

open SevenOne.Balanced

/-- Pair of field origins with two invertible scale factors. -/
abbrev Ticket := F × Fˣ × F × Fˣ
/-- Affine ticket with a parity choice. -/
abbrev Slot := Ticket × Bool

/-- Affine copy of the reference set on the even row side. -/
abbrev evenRow (p : Ticket) := band p.1 p.2.1.val R
/-- Affine copy with negated scale on the odd row side. -/
abbrev oddRow (p : Ticket) := band p.1 (-p.2.1.val) R
/-- Long column keys obtained from the union with the negative double. -/
abbrev longKeys (p : Ticket) := band p.2.2.1 p.2.2.2.val W
/-- Short column keys obtained from the reference triple. -/
abbrev shortKeys (p : Ticket) := band p.2.2.1 p.2.2.2.val T

/-- The Boolean says that the long layer is the even layer.
Row signs are retained in the full nonzero row scale. -/
abbrev mask (a : Slot) : Masks :=
  (pack (evenRow a.1) (oddRow a.1),
    if a.2 then pack (longKeys a.1) (shortKeys a.1) else pack (shortKeys a.1) (longKeys a.1))

/-- Positive eight-by-nine masks with distinct balanced rows and three doubled columns. -/
abbrev target :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.zeroSix

theorem name_ticket {q : C22ProjectiveRoot} {X Y C D : Keys} (f : Panels X Y C D)
    (h : Holds q X Y C D) :
    ∃ p : Ticket, X = evenRow p ∧ Y = oddRow p ∧ C = longKeys p ∧ D = shortKeys p := by
  obtain ⟨y,r,z,l,a,b,i,j,g,t⟩ := recover f h
  exact ⟨(y,Units.mk0 r a,z,Units.mk0 l b),i,j,g,t⟩

theorem short_sub {C D : Keys} (h : (C ∩ D).card = 3) (d : D.card = 3) : D ⊆ C := by
  have t := Finset.eq_of_subset_of_card_le
    (show C ∩ D ⊆ D by intro x hx; exact (Finset.mem_inter.mp hx).2)
    (show D.card ≤ (C ∩ D).card by omega)
  intro x hx
  have hx' : x ∈ C ∩ D := by rw [t]; exact hx
  exact (Finset.mem_inter.mp hx').1

theorem slot_count : Fintype.card Slot = 24200 := by
  simp only [Slot,Ticket,Fintype.card_prod,Fintype.card_units,
    ZMod.card,show Fintype.card Bool = 2 by decide]

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
