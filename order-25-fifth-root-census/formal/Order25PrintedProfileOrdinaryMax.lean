module

public import Order25PrintedProfileMaxima
public import Order25GapPairOrdinaryFrame
public import Order25FifthProfileLaw
import Order25FifthProfileActor
import Order25FifthProfileChart

/-! Transfer the profile maxima to ordinary representatives. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter)
open ProfileData (Directions Offsets sameProfile panel profile_read)

private theorem panel_read (π : Directions) (D : Offsets) :
    GapData.entries (letter π (fun x => D x.1 x.2)) = panel π D := by
  funext i j
  change GapData.phase (letter π (fun x => D x.1 x.2) i j) =
    GapData.phase (ProfileData.entry π D i j)
  apply congrArg GapData.phase
  rw [General.digit_at]
  simp only [ProfileData.entry]; ring

/-- Row chart followed by the original ordered ordinary equivalence, no transpose. -/
@[expose] def hasPrintedProfile (n : Fin 10) (A : GapData.EMatrix) : Prop :=
  ∃ π : Directions, sameProfile (printedProfile n) π ∧
    ∃ D : Offsets, Compare (letter π (fun x => D x.1 x.2)) A

/-- Eliminates relative profile labels without assuming they preserve the zero offset. -/
theorem printed_profile_read (n : Fin 10) (A : GapData.EMatrix) :
    hasPrintedProfile n A ↔ ∃ T : GapData.PhaseTable,
      Compare (letter (printedProfile n) T) A := by
  constructor
  · rintro ⟨π, ⟨g, hg⟩, D, hA⟩
    let E := ProfileData.move (ProfileData.undo g) D
    have strip_self : ProfileData.strip π D D := (ProfileData.point_read π D D).mp rfl
    have e : LegendrePairs.Order25.FifthCensus.ordinary
        (panel (printedProfile n) E) (panel π D) := by
      apply (ProfileData.classify _ _ _ _).mpr
      refine ⟨g, hg, ?_⟩
      change ProfileData.strip π
        (ProfileData.move g (ProfileData.move (ProfileData.undo g) D)) D
      rw [ProfileData.forward]
      exact strip_self
    have move : Compare (letter (printedProfile n) (fun x => E x.1 x.2))
        (letter π (fun x => D x.1 x.2)) := by
      change LegendrePairs.Order25.FifthCensus.ordinary
        (GapData.entries (letter (printedProfile n) (fun x => E x.1 x.2)))
        (GapData.entries (letter π (fun x => D x.1 x.2)))
      simpa only [panel_read] using e
    exact ⟨_, compare_join move hA⟩
  · rintro ⟨T, hT⟩
    refine ⟨printedProfile n, ?_, fun s k => T (s,k), hT⟩
    apply (profile_read _ _).mpr
    intro D
    refine ⟨D, ?_⟩
    exact ProfileData.self _ _

/-- Exact maximum on the physical ordinary closure of the printed profile. -/
theorem printed_profile_greatest (n : Fin 10) :
    IsGreatest {d : ℕ | ∃ A : GapData.EMatrix, hasPrintedProfile n A ∧
      GapData.defect ℝ A = d} (printedProfileMax n) := by
  obtain ⟨bound, at_zero⟩ := printed_profile_real_max n
  refine ⟨⟨letter (printedProfile n) 0, (printed_profile_read _ _).mpr
    ⟨0, compare_self _⟩, at_zero⟩, ?_⟩
  rintro d ⟨A, hA, rfl⟩
  obtain ⟨T, hT⟩ := (printed_profile_read _ _).mp hA
  have e := compare_defect hT (General.sound (printedProfile n) T) ℝ
  change GapData.defect ℝ (letter (printedProfile n) T) = GapData.defect ℝ A at e
  rw [← e]
  exact bound T

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
