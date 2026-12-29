module

public import Order25ProfileStableRoster
public import Order25Profile00011Sectors
import Mathlib.Data.Fin.VecNotation
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod

/-! Combine the stabilizer cases to count the ordinary classes in profile 00123. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines.Orbit (Gamma palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre)
open scoped BigOperators

/-- The normalized permutation labels in the five fibres of 00123. -/
abbrev Labels00123 := palette (printedProfile 6)

/-- The identity and simultaneous reflection s ↦ −s, k ↦ 1−k preserve 00123. -/
@[expose] def actors00123 : Fin 2 → Gamma :=
  ![(permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨1,by decide⟩,0),
   (permFromWords ![0,4,3,2,1] ![0,4,3,2,1] (by decide) (by decide),⟨4,by decide⟩,1)]

/-- The two explicit pairs of substitutions used for the rank matrices of 00123. -/
@[expose] def addresses00123 : Fin 2 → LocalActorAddress :=
  ![⟨![0,1,2,3,4],1,0⟩,
   ⟨![0,4,3,2,1],4,1⟩]

theorem readAddress00123 (i : Fin 2) : (addresses00123 i).Agrees (actors00123 i) := by
  fin_cases i <;> (unfold LocalActorAddress.Agrees; decide)

private theorem exact00123 : ExactSectors 6 actors00123 := by
  intro a b
  rcases a with ⟨a,ha⟩
  rcases LegendrePairs.Order25.Lines.residues a with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (ha rfl)
  all_goals
    rcases LegendrePairs.Order25.Lines.residues b with rfl|rfl|rfl|rfl|rfl <;>
      decide +revert +kernel

private theorem inj00123 : Function.Injective actors00123 := by
  intro i j h
  exact (show ∀ i j : Fin 2, actors00123 i = actors00123 j → i = j by decide) i j h

/-- Index the stabilizer of 00123 by its identity and its reflection. -/
def idx00123 : Stabilizer Labels00123 ≃ Fin 2 :=
  stableEquivOfRoster 6 actors00123 inj00123 (exact_actor_roster 6 actors00123 exact00123)

theorem idx00123_actor (i : Fin 2) : (idx00123.symm i).val = actors00123 i :=
  stableEquivOfRoster_actor 6 actors00123 inj00123
    (exact_actor_roster 6 actors00123 exact00123) i

/-- The pivot lists for the two matrices of 00123 have lengths 18 and 21. -/
@[expose] def pivots00123 : Fin 2 → List (Fin 25 × Fin 45 × F) :=
  ![[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
      (10,6,4),(11,15,1),(13,17,1),(15,7,4),(16,16,1),(17,18,1),(20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,20,3),(13,17,1),(14,22,2),(15,7,4),(16,16,1),(17,18,1),(20,8,4),
       (21,19,1),(22,21,4)]]

/-- Match the Schur reduction of either matrix of 00123 to its stabilizer element. -/
def checked00123 (i : Fin 2) (s : List FlatStep) (q : s.map FlatStep.pivot = pivots00123 i)
    (h : FlatChecked ((addresses00123 i).matrix Labels00123) s) :
    CheckedProfileTicket Labels00123 (idx00123.symm i) (pivots00123 i) :=
  ⟨addresses00123 i,by rw [idx00123_actor]; exact readAddress00123 i,s,q,h⟩

theorem ordinary00123_from_tickets
    (tickets : ∀ i, CheckedProfileTicket Labels00123 (idx00123.symm i) (pivots00123 i)) :
    Nat.card (OrdinaryFibre (printedProfile 6)) = 39375 := by
  have h := checked_profile_average Labels00123 idx00123 pivots00123 tickets
  have e : (∑ i : Fin 2, (5:ℕ)^(25-(pivots00123 i).length)) = 78750 := by decide
  rw [e,read_printed_palette] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
