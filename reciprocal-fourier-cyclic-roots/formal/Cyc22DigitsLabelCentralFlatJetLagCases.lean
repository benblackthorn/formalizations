module

public import Cyc22DigitsLabelCentralFlatJetLag

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The order is that of the signed-filter record, not a
quotient by radius inversion. One representative per ± pair. -/
@[expose] def rims : Fin 14 → Keys × F :=
  ![({5,8,10},5),({3,8,9},1),
    ({3,7,9},2),({3,5,9},5),
    ({3,4,9},1),({2,4,7},2),
    ({5,7,8,10},5),({4,7,9,10},1),
    ({4,5,6,10},4),({2,7,8,10},2),
    ({2,6,7,8},3),({2,4,5,10},5),
    ({2,4,5,7},2),({2,3,5,8},1)]

/-- Table of integer lags for the rim configurations. -/
@[expose] def rimLag : Fin 14 → ℤ :=
  ![28,-12,8,-8,-12,-28,-12,-24,20,8,20,-8,12,-24]

/-- Centered triple consisting of zero and two opposite sites. -/
abbrev straight (s : F) : Labels := ![0,s,-s]
/-- Standard skew triple at one, two and eight. -/
abbrev skewBase : Labels := ![1,2,8]
/-- Standard skew triple or its coordinatewise negation. -/
abbrev displaced (e : Bool) : Labels := if e then skewBase else -skewBase
/-- Coordinatewise reflection in the midpoint of zero and one. -/
abbrev mirror1 (t : Labels) : Labels := fun i => 1-t i
/-- Four keys of the delayed case. -/
abbrev delayed : Keys := {2,5,7,10}

/-- Two four-element key sets of the bend cases. -/
@[expose] def bends : Fin 2 → Keys := ![{4,7,9,10},{2,3,5,8}]

/-- Presence of a key set and squared scale in the rim list. -/
abbrev RimRecord (N : Keys) (ρ : F) :=
  ∃ i, (rims i).1 = N ∧ (rims i).2^2 = ρ

/-- Membership of a key set in the two bend patterns. -/
abbrev BendRecord (N : Keys) := ∃ i, bends i = N

theorem rim_unit (i : Fin 14) : (rims i).2 ≠ 0 := by fin_cases i <;> decide
theorem rim_nonzero (i : Fin 14) : rimLag i ≠ 0 := by fin_cases i <;> decide

/-- Lag evaluated on straight triples with the prescribed rim scale. -/
abbrev rimValue (i : Fin 14) := lag (rims i).1 (straight 1) (straight (rims i).2)
/-- Lag evaluated on the same skew triple for a bend pattern. -/
abbrev bendValue (i : Fin 2) := lag (bends i) skewBase skewBase
/-- Lag of a displaced skew triple and its reflection. -/
abbrev delayValue (e : Bool) := lag delayed (displaced e) (mirror1 (displaced e))

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
