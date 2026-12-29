module

public import Order25ProfileStableRoster
public import Order25Profile00011Sectors
import Mathlib.Data.Fin.VecNotation
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod

/-! Combine the stabilizer cases to count the ordinary classes in profile 00121. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines.Orbit (Gamma palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre)
open scoped BigOperators

/-- The five permutation cosets in the normalized word 00121. -/
abbrev Labels00121 := palette (printedProfile 5)

/-- The four substitutions preserving 00121 use two row permutations and four affine fibre maps. -/
@[expose] def actors00121 : Fin 4 → Gamma :=
  ![(permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨1,by decide⟩,0),
   (permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨4,by decide⟩,1),
   (permFromWords ![3,1,4,0,2] ![3,1,4,0,2] (by decide) (by decide),⟨2,by decide⟩,2),
   (permFromWords ![3,1,4,0,2] ![3,1,4,0,2] (by decide) (by decide),⟨3,by decide⟩,4)]

/-- Row images and affine coefficients for the four combined matrices of profile 00121. -/
@[expose] def addresses00121 : Fin 4 → LocalActorAddress :=
  ![⟨![0,1,2,3,4],1,0⟩,
   ⟨![0,1,2,3,4],4,1⟩,
   ⟨![3,1,4,0,2],2,2⟩,
   ⟨![3,1,4,0,2],3,4⟩]

theorem readAddress00121 (i : Fin 4) : (addresses00121 i).Agrees (actors00121 i) := by
  fin_cases i <;> (unfold LocalActorAddress.Agrees; decide)

private theorem exact00121 : ExactSectors 5 actors00121 := by
  intro a b
  rcases a with ⟨a,ha⟩
  rcases LegendrePairs.Order25.Lines.residues a with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (ha rfl)
  all_goals
    rcases LegendrePairs.Order25.Lines.residues b with rfl|rfl|rfl|rfl|rfl <;>
      decide +revert +kernel

private theorem inj00121 : Function.Injective actors00121 := by
  intro i j h
  exact (show ∀ i j : Fin 4, actors00121 i = actors00121 j → i = j by decide) i j h

/-- Index the four stabilizer elements of 00121 by their positions in the substitution list. -/
def idx00121 : Stabilizer Labels00121 ≃ Fin 4 :=
  stableEquivOfRoster 5 actors00121 inj00121 (exact_actor_roster 5 actors00121 exact00121)

theorem idx00121_actor (i : Fin 4) : (idx00121.symm i).val = actors00121 i :=
  stableEquivOfRoster_actor 5 actors00121 inj00121
    (exact_actor_roster 5 actors00121 exact00121) i

/-- The pivot lists for profile 00121 have lengths 18, 20, 22 and 22. -/
@[expose] def pivots00121 : Fin 4 → List (Fin 25 × Fin 45 × F) :=
  ![[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
      (10,6,4),(11,15,1),(13,17,1),(15,7,4),(16,16,1),(17,18,1),(20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,20,3),(13,17,1),(14,21,1),(15,7,4),(16,16,1),(17,18,1),(20,8,4),
       (21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,20,4),(13,17,1),(14,21,3),(15,7,4),(16,16,1),(17,18,1),(18,22,4),
       (19,25,3),(20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,20,4),(13,17,1),(14,25,3),(15,7,4),(16,16,1),(17,18,1),(18,22,4),
       (19,21,2),(20,8,4),(21,19,1)]]

/-- Match a checked Schur reduction to its indexed substitution for profile 00121. -/
def checked00121 (i : Fin 4) (s : List FlatStep) (q : s.map FlatStep.pivot = pivots00121 i)
    (h : FlatChecked ((addresses00121 i).matrix Labels00121) s) :
    CheckedProfileTicket Labels00121 (idx00121.symm i) (pivots00121 i) :=
  ⟨addresses00121 i,by rw [idx00121_actor]; exact readAddress00121 i,s,q,h⟩

theorem ordinary00121_from_tickets
    (tickets : ∀ i, CheckedProfileTicket Labels00121 (idx00121.symm i) (pivots00121 i)) :
    Nat.card (OrdinaryFibre (printedProfile 5)) = 20375 := by
  have h := checked_profile_average Labels00121 idx00121 pivots00121 tickets
  have e : (∑ i : Fin 4, (5:ℕ)^(25-(pivots00121 i).length)) = 81500 := by decide
  rw [e,read_printed_palette] at h
  exact Nat.mul_left_cancel (by decide : 0 < 4) h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
