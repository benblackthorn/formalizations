module

public import RFT31TernaryStatement
public import RFT31NamedStatement
public import RFT31FurtherStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- Indices for 29 starting families and six additional families. -/
abbrev Origin := Fin 29 ⊕ Fin 6
/-- Indices of the eighteen target presentations. -/
abbrev Target := Fin 18

/-- The six further signed inputs, the labelled normalized orbit
representatives and the designated opposite-phase label are data.
No such historical table is chosen by this declaration. -/
structure Lists where
  /-- Complex colour parameter for the 29 starting families. -/
  third : ℂ
  /-- Six further inputs of the roster. -/
  further : Fin 6 → Further.Raw
  /-- Target circle presentation for each of the eighteen labels. -/
  circle : Target → Presentation
  /-- Distinguished target of the roster. -/
  opposite : Target

/-- Presentation supplied at the chosen starting or additional index. -/
noncomputable abbrev supplied (D : Lists) : Origin → Presentation
  | .inl i => started i D.third
  | .inr j => Further.source (D.further j)

/-- Primitive cube root and sample conditions on all additional inputs. -/
@[expose] def sampleGate (D : Lists) : Prop :=
  IsPrimitiveRoot D.third 3 ∧ ∀ j, Further.samples (D.further j)

/-- One sufficient comparison, with the original P17 slot distinguished.
No assertion that this is the historical definition of equivalence. -/
@[expose] def imageGate (D : Lists) : Prop :=
  ∃ f : Origin → Target, Function.Surjective f ∧ f (.inl 16) = D.opposite ∧
    ∀ i, tracked (supplied D i) (D.circle (f i))

/-- The only unfilled provider. It calls for source tests and actual
comparisons, never a premise about the number of mates or fibre dimensions. -/
@[expose] def provider (D : Lists) : Prop :=
  sampleGate D ∧ imageGate D ∧
    ∀ j, Further.guards (D.further j) ∨
      ∃ i, tracked (started i D.third) (Further.source (D.further j))

/-- Ternary, ninth-root and signed starting conditions independent of the extra list. -/
@[expose] def independent : Prop :=
  Ternary.ternaryBullet ∧ NamedNine.namedNinth ∧ signedStarts ∧ startsTracked

/-- Torsion partner conditions on the supplied and target presentations. -/
@[expose] def allTorsion (D : Lists) : Prop :=
  (∀ i t, IsOfFinOrder t → torsionEnds (supplied D i t)) ∧
    (∀ j t, IsOfFinOrder t → torsionEnds (D.circle j t))

/-- Presentation condition for the family and every tracked family. -/
@[expose] def allMembers (F : Presentation) (ω : ℂ) : Prop :=
  atPresentation F ω ∧ ∀ G, tracked F G → atPresentation G ω

/-- Full fibre conditions at torsion parameters throughout the tracked families. -/
@[expose] def oppositeMembers (F : Presentation) (ω : ℂ) : Prop :=
  (∀ t, IsOfFinOrder t → fullEnds ω (F t)) ∧
    (∀ G, tracked F G → ∀ t, IsOfFinOrder t → fullEnds ω (G t))

/-- The conditional fixed-shore theorem. The three different quantifiers are
all torsion mates, generic full schemes and all full schemes on the named
opposite-phase circle at torsion parameters. -/
@[expose] def conclusion (D : Lists) : Prop :=
  independent ∧ allTorsion D ∧ ∀ ω : ℂ, IsPrimitiveRoot ω 26 →
    (∀ i, allMembers (supplied D i) ω) ∧
    (∀ j, allMembers (D.circle j) ω) ∧
    oppositeMembers (D.circle D.opposite) ω

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster
