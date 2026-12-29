module

public import Order25FifthProfileLaw
public import Order25LinesProject
public import Order25RowDimension

/-! Identify the phase quotient with its coordinate vector space. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines.Orbit (project project_eq project_onto)
open Order25.RowIncidence.Geometry (Q)

private theorem project_raw_onto (π : Directions) :
    Function.Surjective (fun D : Offsets => project π (raw D)) := by
  intro z
  obtain ⟨X, hX⟩ := project_onto π z
  refine ⟨fun s k => X k s, ?_⟩
  exact hX

private theorem page_to_Q_eq (π : Directions) (D E : Offsets) :
    project π (raw D) = project π (raw E) ↔ strip π D E :=
  (project_eq π (raw D) (raw E)).trans (residual_iff π D E)

/-- Identify phase pages before the stabilizer action with the linear quotient in the Burnside
calculation. Raw orders the coordinates by k and then s. -/
def pageToQ (π : Directions) : Phases π → Q π :=
  Quot.lift (fun D => project π (raw D)) (fun D E h => (page_to_Q_eq π D E).mpr h)

theorem pageToQ_at (π : Directions) (D : Offsets) :
    pageToQ π (page π D) = project π (raw D) := by rfl

theorem pageToQ_bijective (π : Directions) : Function.Bijective (pageToQ π) := by
  constructor
  · intro a b
    obtain ⟨D,rfl⟩ := Quot.exists_rep a
    obtain ⟨E,rfl⟩ := Quot.exists_rep b
    intro h
    exact Quot.sound ((page_to_Q_eq π D E).mp h)
  · intro q
    obtain ⟨D,hD⟩ := project_raw_onto π q
    exact ⟨page π D,hD⟩

/-- This transports the phase pages, not the full stabilizer or transpose quotient. -/
def pageLinearSpace (π : Directions) : Phases π ≃ Q π :=
  Equiv.ofBijective (pageToQ π) (pageToQ_bijective π)

end LegendrePairs.Order25.FifthCensus.ProfileData
end
