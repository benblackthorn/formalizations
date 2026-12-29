module

public import Order25ProfileStableRoster
public import Order25Profile00011Sectors
import Mathlib.Data.Fin.VecNotation
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod

/-! Combine the stabilizer cases to count the ordinary classes in profile 01254. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines.Orbit (Gamma palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre)
open scoped BigOperators

/-- The five distinct output-affine cosets in the order prescribed by 01254. -/
abbrev Labels01254 := palette (printedProfile 9)

/-- The twenty changes of row and fibre labels that preserve the profile 01254. -/
@[expose] def actors01254 : Fin 20 → Gamma :=
  ![(permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨1,by decide⟩,0),
   (permFromWords ![0,2,3,4,1] ![0,4,1,2,3] (by decide) (by decide),⟨3,by decide⟩,3),
   (permFromWords ![0,3,4,1,2] ![0,3,4,1,2] (by decide) (by decide),⟨4,by decide⟩,2),
   (permFromWords ![0,4,1,2,3] ![0,2,3,4,1] (by decide) (by decide),⟨2,by decide⟩,4),
   (permFromWords ![1,0,2,4,3] ![1,0,2,4,3] (by decide) (by decide),⟨4,by decide⟩,4),
   (permFromWords ![1,2,4,3,0] ![4,0,1,3,2] (by decide) (by decide),⟨2,by decide⟩,1),
   (permFromWords ![1,3,0,2,4] ![2,0,3,1,4] (by decide) (by decide),⟨3,by decide⟩,0),
   (permFromWords ![1,4,3,0,2] ![3,0,4,2,1] (by decide) (by decide),⟨1,by decide⟩,2),
   (permFromWords ![2,0,3,1,4] ![1,3,0,2,4] (by decide) (by decide),⟨2,by decide⟩,0),
   (permFromWords ![2,1,4,0,3] ![3,1,0,4,2] (by decide) (by decide),⟨3,by decide⟩,4),
   (permFromWords ![2,3,1,4,0] ![4,2,0,1,3] (by decide) (by decide),⟨1,by decide⟩,1),
   (permFromWords ![2,4,0,3,1] ![2,4,0,3,1] (by decide) (by decide),⟨4,by decide⟩,3),
   (permFromWords ![3,0,4,2,1] ![1,4,3,0,2] (by decide) (by decide),⟨1,by decide⟩,3),
   (permFromWords ![3,1,0,4,2] ![2,1,4,0,3] (by decide) (by decide),⟨2,by decide⟩,2),
   (permFromWords ![3,2,1,0,4] ![3,2,1,0,4] (by decide) (by decide),⟨4,by decide⟩,0),
   (permFromWords ![3,4,2,1,0] ![4,3,2,0,1] (by decide) (by decide),⟨3,by decide⟩,1),
   (permFromWords ![4,0,1,3,2] ![1,2,4,3,0] (by decide) (by decide),⟨3,by decide⟩,2),
   (permFromWords ![4,1,3,2,0] ![4,1,3,2,0] (by decide) (by decide),⟨4,by decide⟩,1),
   (permFromWords ![4,2,0,1,3] ![2,3,1,4,0] (by decide) (by decide),⟨1,by decide⟩,4),
   (permFromWords ![4,3,2,0,1] ![3,4,2,1,0] (by decide) (by decide),⟨2,by decide⟩,3)]

/-- The row images and affine fibre maps used for all twenty matrices of 01254. -/
@[expose] def addresses01254 : Fin 20 → LocalActorAddress :=
  ![⟨![0,1,2,3,4],1,0⟩,
   ⟨![0,2,3,4,1],3,3⟩,
   ⟨![0,3,4,1,2],4,2⟩,
   ⟨![0,4,1,2,3],2,4⟩,
   ⟨![1,0,2,4,3],4,4⟩,
   ⟨![1,2,4,3,0],2,1⟩,
   ⟨![1,3,0,2,4],3,0⟩,
   ⟨![1,4,3,0,2],1,2⟩,
   ⟨![2,0,3,1,4],2,0⟩,
   ⟨![2,1,4,0,3],3,4⟩,
   ⟨![2,3,1,4,0],1,1⟩,
   ⟨![2,4,0,3,1],4,3⟩,
   ⟨![3,0,4,2,1],1,3⟩,
   ⟨![3,1,0,4,2],2,2⟩,
   ⟨![3,2,1,0,4],4,0⟩,
   ⟨![3,4,2,1,0],3,1⟩,
   ⟨![4,0,1,3,2],3,2⟩,
   ⟨![4,1,3,2,0],4,1⟩,
   ⟨![4,2,0,1,3],1,4⟩,
   ⟨![4,3,2,0,1],2,3⟩]

theorem readAddress01254 (i : Fin 20) : (addresses01254 i).Agrees (actors01254 i) := by
  fin_cases i <;> (unfold LocalActorAddress.Agrees; decide)

private theorem exact01254 : ExactSectors 9 actors01254 := by
  intro a b
  rcases a with ⟨a,ha⟩
  rcases LegendrePairs.Order25.Lines.residues a with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (ha rfl)
  all_goals
    rcases LegendrePairs.Order25.Lines.residues b with rfl|rfl|rfl|rfl|rfl <;>
      decide +revert +kernel

private theorem inj01254 : Function.Injective actors01254 := by
  intro i j h
  exact (show ∀ i j : Fin 20, actors01254 i = actors01254 j → i = j by decide) i j h

/-- Index the full stabilizer of profile 01254 by its twenty distinct substitutions. -/
def idx01254 : Stabilizer Labels01254 ≃ Fin 20 :=
  stableEquivOfRoster 9 actors01254 inj01254 (exact_actor_roster 9 actors01254 exact01254)

theorem idx01254_actor (i : Fin 20) : (idx01254.symm i).val = actors01254 i :=
  stableEquivOfRoster_actor 9 actors01254 inj01254
    (exact_actor_roster 9 actors01254 exact01254) i

/-- The ordered pivot lists for 01254 distinguish ranks 18, 21 and 23. -/
@[expose] def pivots01254 : Fin 20 → List (Fin 25 × Fin 45 × F) :=
  ![[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
      (10,6,4),(11,15,1),(12,17,1),(13,16,2),(15,7,4),(16,18,1),(20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,1),(18,22,3),
       (19,30,2),(20,8,4),(21,19,1),(22,26,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(15,7,4),(16,18,1),(17,20,4),(18,21,3),(19,22,4),
       (20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,4),(18,26,2),
       (19,30,1),(20,8,4),(21,19,1),(22,22,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,1),(18,22,3),
       (20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,25,2),(15,7,4),(16,18,1),(18,20,2),(19,21,4),
       (20,8,4),(21,19,1),(22,22,3),(23,26,3)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,25,2),(15,7,4),(16,18,1),(17,20,3),(18,21,1),
       (19,30,1),(20,8,4),(21,19,1),(22,26,3)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,4),(18,22,3),
       (19,25,1),(20,8,4),(21,19,1),(22,30,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,25,3),(15,7,4),(16,18,1),(17,20,4),(18,21,4),
       (19,30,2),(20,8,4),(21,19,1),(22,26,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,25,3),(15,7,4),(16,18,1),(17,20,4),(18,21,2),
       (19,22,4),(20,8,4),(21,19,1),(23,26,4)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,1),(18,22,3),
       (19,25,4),(20,8,4),(21,19,1),(22,30,2)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(18,21,2),(20,8,4),
       (21,19,1),(22,22,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,25,3),(15,7,4),(16,18,1),(17,20,3),(18,21,3),
       (19,22,1),(20,8,4),(21,19,1),(22,30,4)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,1),(18,22,3),
       (19,25,3),(20,8,4),(21,19,1),(23,26,2)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,25,3),(15,7,4),(16,18,1),(17,20,4),(18,26,4),
       (20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,4),(15,7,4),(16,18,1),(17,21,1),(18,25,2),
       (19,26,1),(20,8,4),(21,19,1),(22,22,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,3),(15,7,4),(16,18,1),(18,21,3),(19,25,4),
       (20,8,4),(21,19,1),(22,22,4),(23,26,3)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,3),(15,7,4),(16,18,1),(17,21,4),(18,22,1),
       (20,8,4),(21,19,1)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,3),(15,7,4),(16,18,1),(17,21,1),(18,22,3),
       (19,25,2),(20,8,4),(21,19,1),(22,30,3)],
   [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
       (10,6,4),(11,15,1),(12,17,1),(13,16,2),(14,20,3),(15,7,4),(16,18,1),(17,21,4),(18,22,2),
       (19,25,2),(20,8,4),(21,19,1),(22,26,2)]]

/-- Associate a verified Schur reduction to its indexed stabilizer element for 01254. -/
def checked01254 (i : Fin 20) (s : List FlatStep) (q : s.map FlatStep.pivot = pivots01254 i)
    (h : FlatChecked ((addresses01254 i).matrix Labels01254) s) :
    CheckedProfileTicket Labels01254 (idx01254.symm i) (pivots01254 i) :=
  ⟨addresses01254 i,by rw [idx01254_actor]; exact readAddress01254 i,s,q,h⟩

theorem ordinary01254_from_tickets
    (tickets : ∀ i, CheckedProfileTicket Labels01254 (idx01254.symm i) (pivots01254 i)) :
    Nat.card (OrdinaryFibre (printedProfile 9)) = 4080 := by
  have h := checked_profile_average Labels01254 idx01254 pivots01254 tickets
  have e : (∑ i : Fin 20, (5:ℕ)^(25-(pivots01254 i).length)) = 81600 := by decide
  rw [e,read_printed_palette] at h
  exact Nat.mul_left_cancel (by decide : 0 < 20) h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
