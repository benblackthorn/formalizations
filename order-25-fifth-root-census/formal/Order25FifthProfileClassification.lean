module

public import Order25FifthProfileStatement
import Order25FifthProfileLaw
import Order25FifthProfileActor

public section

/- The orbit is the actual image of phase classes under the stabilizer;
   no labelled orbit list is supplied. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped Classical


theorem membership (π : Directions) (D E : Offsets) :
    page π E ∈ orbit π D ↔ ordinary (panel π D) (panel π E) := by
  rw [classify]
  change (∃ g, stabilizes π g ∧ page π (move g D) = page π E) ↔ _
  constructor
  · rintro ⟨g,a,e⟩
    exact ⟨g,a,(page_iff _ _ _).mp e⟩
  · rintro ⟨g,a,e⟩
    exact ⟨g,a,(page_iff _ _ _).mpr e⟩

theorem orbit_read (π : Directions) (D E : Offsets) :
    ordinary (panel π D) (panel π E) ↔ orbit π D = orbit π E := by
  constructor
  · intro e
    apply Set.ext
    intro x
    induction x using Quot.ind with
    | _ T =>
      change page π T ∈ orbit π D ↔ page π T ∈ orbit π E
      rw [membership,membership]
      exact ⟨fun d => compose (reverse e) d,fun d => compose e d⟩
  · intro e
    apply (membership π D E).mp
    rw [e]
    exact (membership π E E).mpr (self π E)

/-- A single matched offset pair suffices; the source offset is fixed before the iff. -/
theorem individual (π σ : Directions) (D : Offsets) :
    sameProfile π σ ↔ ∃ E, ordinary (panel π D) (panel σ E) := by
  constructor
  · intro p
    exact (profile_read π σ).mp p D
  · rintro ⟨E,e⟩
    obtain ⟨g,a,_⟩ := (classify π σ D E).mp e
    exact ⟨g,a⟩

/-- The printed profile and page laws with exact membership in the original orbit. -/
theorem profiles_with_membership :
    ((∀ π σ D, sameProfile π σ ↔ ∃ E, ordinary (panel π D) (panel σ E)) ∧
    (∀ π D E, page π D = page π E ↔ strip π D E) ∧
    (∀ π g, stabilizes π g →
       ∃ f : Phases π ≃ Phases π, ∀ D, f (page π D) = page π (move g D)) ∧
    (∀ π D E, ordinary (panel π D) (panel π E) ↔ orbit π D = orbit π E)) ∧
    (∀ π D E, page π E ∈ orbit π D ↔ ordinary (panel π D) (panel π E)) :=
  ⟨⟨individual,page_iff,fun π g h => ⟨permutation π g h,fun _ => rfl⟩,orbit_read⟩,membership⟩

theorem profiles : profileClaim := profiles_with_membership.1

end LegendrePairs.Order25.FifthCensus.ProfileData
end
