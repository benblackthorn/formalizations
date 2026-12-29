module

public import Order25ProfileStableRoster
public import Order25Profile00011Sectors
import Mathlib.Data.Fin.VecNotation
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod

/-! Combine the stabilizer cases to count the ordinary classes in profile 01234. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines.Orbit (Gamma palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre)
open scoped BigOperators

/-- The normalized permutation labels for the profile using the first five distinct cosets. -/
abbrev Labels01234 := palette (printedProfile 8)

/-- The four substitutions that preserve profile 01234 up to affine output changes. -/
@[expose] def actors01234 : Fin 4 → Gamma :=
  ![(permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨1,by decide⟩,0),
   (permFromWords ![2,1,4,0,3] ![3,1,0,4,2] (by decide) (by decide),⟨3,by decide⟩,4),
   (permFromWords ![3,1,0,4,2] ![2,1,4,0,3] (by decide) (by decide),⟨2,by decide⟩,2),
   (permFromWords ![4,1,3,2,0] ![4,1,3,2,0] (by decide) (by decide),⟨4,by decide⟩,1)]

/-- Explicit row images and affine coefficients for the four rank matrices of 01234. -/
@[expose] def addresses01234 : Fin 4 → LocalActorAddress :=
  ![⟨![0,1,2,3,4],1,0⟩,
   ⟨![2,1,4,0,3],3,4⟩,
   ⟨![3,1,0,4,2],2,2⟩,
   ⟨![4,1,3,2,0],4,1⟩]

theorem readAddress01234 (i : Fin 4) : (addresses01234 i).Agrees (actors01234 i) := by
  fin_cases i <;> (unfold LocalActorAddress.Agrees; decide)

private theorem exact01234 : ExactSectors 8 actors01234 := by
  intro a b
  rcases a with ⟨a,ha⟩
  rcases LegendrePairs.Order25.Lines.residues a with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (ha rfl)
  all_goals
    rcases LegendrePairs.Order25.Lines.residues b with rfl|rfl|rfl|rfl|rfl <;>
      decide +revert +kernel

private theorem inj01234 : Function.Injective actors01234 := by
  intro i j h
  exact (show ∀ i j : Fin 4, actors01234 i = actors01234 j → i = j by decide) i j h

/-- Identify the stabilizer of 01234 with the four indices of the substitution list. -/
def idx01234 : Stabilizer Labels01234 ≃ Fin 4 :=
  stableEquivOfRoster 8 actors01234 inj01234 (exact_actor_roster 8 actors01234 exact01234)

theorem idx01234_actor (i : Fin 4) : (idx01234.symm i).val = actors01234 i :=
  stableEquivOfRoster_actor 8 actors01234 inj01234
    (exact_actor_roster 8 actors01234 exact01234) i

/-- The four pivot lists for 01234 have lengths 18, 23, 23 and 21. -/
@[expose] def pivots01234 : Fin 4 → List (Fin 25 × Fin 45 × F) :=
  ![[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
      (10,6,4),(11,15,1),(12,17,1),(13,16,2),(15,7,4),(16,18,1),(20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,25,3),(15,7,4),(16,18,1),(17,20,1),(18,21,1),
       (19,22,2),(20,8,4),(21,19,1),(23,26,4)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,1),(18,22,2),
       (19,25,3),(20,8,4),(21,19,1),(23,26,2)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,3),(15,7,4),(16,18,1),(17,21,2),(18,22,1),
       (20,8,4),(21,19,1)]]

/-- Attach a verified elimination to the specified substitution preserving 01234. -/
def checked01234 (i : Fin 4) (s : List FlatStep) (q : s.map FlatStep.pivot = pivots01234 i)
    (h : FlatChecked ((addresses01234 i).matrix Labels01234) s) :
    CheckedProfileTicket Labels01234 (idx01234.symm i) (pivots01234 i) :=
  ⟨addresses01234 i,by rw [idx01234_actor]; exact readAddress01234 i,s,q,h⟩

theorem ordinary01234_from_tickets
    (tickets : ∀ i, CheckedProfileTicket Labels01234 (idx01234.symm i) (pivots01234 i)) :
    Nat.card (OrdinaryFibre (printedProfile 8)) = 19700 := by
  have h := checked_profile_average Labels01234 idx01234 pivots01234 tickets
  have e : (∑ i : Fin 4, (5:ℕ)^(25-(pivots01234 i).length)) = 78800 := by decide
  rw [e,read_printed_palette] at h
  exact Nat.mul_left_cancel (by decide : 0 < 4) h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
