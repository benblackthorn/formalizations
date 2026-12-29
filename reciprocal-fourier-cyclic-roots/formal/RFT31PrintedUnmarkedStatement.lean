module

public import RFT31FaceVocabulary
public import RFT31OriginalSixData

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- The original literal signed inputs and the 18 representatives.
The unmarked statement uses only the presentations of this display. -/
noncomputable abbrev originalDisplay (ζ : ℂ) : Lists :=
  asList (Mod60.display ζ RFT31.OriginalSix.Pilot.FaceBridge.candidate18)

/-- Torsion points and generic parameters on the 18 listed orbits;
the exception at torsion parameters is tested on the 35 presentations. -/
@[expose] def CircleCore (ζ : ℂ) : Prop :=
  let D := originalDisplay ζ
  (∀ j : Target, onOrbit (D.circle j)) ∧
    ∀ ω : ℂ, IsPrimitiveRoot ω 26 →
      (∀ (i : Origin) (t : ℂ), IsOfFinOrder t → t ^ 12 ≠ 1 → schemes ω (supplied D i t)) ∧
      (∀ j : Target, ∃ E : Set ℂ, E.Finite ∧
        ∀ t : ℂ, ‖t‖ = 1 → t ∉ E → schemes ω (D.circle j t))

/-- The original fixed-row clauses and the unmarked circle clauses. -/
@[expose] def Unmarked : Prop :=
  ternaryClause ∧ ninthClause ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ 60 → CircleCore ζ

/-- The additional conclusion at every torsion parameter on the
designated representative. The index is an input, not fixed here. -/
@[expose] def Marked (j : Target) : Prop :=
  ∀ ζ ω : ℂ, IsPrimitiveRoot ζ 60 → IsPrimitiveRoot ω 26 →
    ∀ t : ℂ, IsOfFinOrder t → schemes ω ((originalDisplay ζ).circle j t)

/-- The complete assertion if the manuscript's designation is given
as an index in this exact display. This definition does not infer it. -/
@[expose] def Clauses (j : Target) : Prop := Unmarked ∧ Marked j

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
