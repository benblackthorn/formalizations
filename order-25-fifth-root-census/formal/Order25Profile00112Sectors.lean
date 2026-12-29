module

public import Order25ProfileStableRoster
public import Order25Profile00011Sectors
import Mathlib.Data.Fin.VecNotation
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod

/-! Combine the stabilizer cases to count the ordinary classes in profile 00112. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines.Orbit (Gamma palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre)
open scoped BigOperators

/-- The five permutation cosets in the normalized word 00112. -/
abbrev Labels00112 := palette (printedProfile 4)

/-- The identity and the row permutation with images 31402 paired with k ↦ 3−k. -/
@[expose] def actors00112 : Fin 2 → Gamma :=
  ![(permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨1,by decide⟩,0),
   (permFromWords ![3,1,4,0,2] ![3,1,4,0,2] (by decide) (by decide),⟨4,by decide⟩,3)]

/-- The two sets of row images and affine coefficients used for the matrices of 00112. -/
@[expose] def addresses00112 : Fin 2 → LocalActorAddress :=
  ![⟨![0,1,2,3,4],1,0⟩,
   ⟨![3,1,4,0,2],4,3⟩]

theorem readAddress00112 (i : Fin 2) : (addresses00112 i).Agrees (actors00112 i) := by
  fin_cases i <;> (unfold LocalActorAddress.Agrees; decide)

private theorem exact00112 : ExactSectors 4 actors00112 := by
  intro a b
  rcases a with ⟨a,ha⟩
  rcases LegendrePairs.Order25.Lines.residues a with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (ha rfl)
  all_goals
    rcases LegendrePairs.Order25.Lines.residues b with rfl|rfl|rfl|rfl|rfl <;>
      decide +revert +kernel

private theorem inj00112 : Function.Injective actors00112 := by
  intro i j h
  exact (show ∀ i j : Fin 2, actors00112 i = actors00112 j → i = j by decide) i j h

/-- Index the two stabilizer elements of profile 00112 without repetitions. -/
def idx00112 : Stabilizer Labels00112 ≃ Fin 2 :=
  stableEquivOfRoster 4 actors00112 inj00112 (exact_actor_roster 4 actors00112 exact00112)

theorem idx00112_actor (i : Fin 2) : (idx00112.symm i).val = actors00112 i :=
  stableEquivOfRoster_actor 4 actors00112 inj00112
    (exact_actor_roster 4 actors00112 exact00112) i

/-- The two ordered pivot lists of lengths 18 and 21 for profile 00112. -/
@[expose] def pivots00112 : Fin 2 → List (Fin 25 × Fin 45 × F) :=
  ![[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
      (10,6,4),(11,15,1),(13,17,1),(15,7,4),(16,16,1),(18,18,1),(20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,20,4),(13,17,1),(14,21,3),(15,7,4),(16,16,1),(18,18,1),(20,8,4),
       (21,19,1),(22,22,1)]]

/-- Use the pivot order and Schur identities to certify a stabilizer rank for profile 00112. -/
def checked00112 (i : Fin 2) (s : List FlatStep) (q : s.map FlatStep.pivot = pivots00112 i)
    (h : FlatChecked ((addresses00112 i).matrix Labels00112) s) :
    CheckedProfileTicket Labels00112 (idx00112.symm i) (pivots00112 i) :=
  ⟨addresses00112 i,by rw [idx00112_actor]; exact readAddress00112 i,s,q,h⟩

theorem ordinary00112_from_tickets
    (tickets : ∀ i, CheckedProfileTicket Labels00112 (idx00112.symm i) (pivots00112 i)) :
    Nat.card (OrdinaryFibre (printedProfile 4)) = 39375 := by
  have h := checked_profile_average Labels00112 idx00112 pivots00112 tickets
  have e : (∑ i : Fin 2, (5:ℕ)^(25-(pivots00112 i).length)) = 78750 := by decide
  rw [e,read_printed_palette] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
