module

public import Order25ProfileStableRoster
public import Order25CheckedProfileTicket
import Mathlib.Data.Fin.VecNotation
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod

/-! Combine the stabilizer cases to count the ordinary classes in profile 00011. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open LegendrePairs.Order25.Lines.Orbit (Gamma palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre)
open scoped BigOperators

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Data-only permutation constructor; inverse words are independently checked. -/
@[expose] def permFromWords (f b : Fin 5 → F)
    (left : ∀ s : F, b ⟨(f ⟨s.val,ZMod.val_lt s⟩).val,ZMod.val_lt _⟩ = s)
    (right : ∀ s : F, f ⟨(b ⟨s.val,ZMod.val_lt s⟩).val,ZMod.val_lt _⟩ = s) :
    Equiv.Perm F :=
  ⟨fun s => f ⟨s.val,ZMod.val_lt s⟩,fun s => b ⟨s.val,ZMod.val_lt s⟩,left,right⟩

/-- The five output-affine cosets of the permutations in profile 00011. -/
abbrev Labels00011 := palette (printedProfile 2)

/-- The eight row and fibre changes that preserve the normalized profile 00011. -/
@[expose] def actors00011 : Fin 8 → Gamma :=
  ![
    (permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨1,by decide⟩,0),
    (permFromWords ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),⟨4,by decide⟩,2),
    (permFromWords ![2,1,0,4,3] ![2,1,0,4,3] (by decide) (by decide),⟨1,by decide⟩,0),
    (permFromWords ![2,1,0,4,3] ![2,1,0,4,3] (by decide) (by decide),⟨4,by decide⟩,2),
    (permFromWords ![3,1,4,2,0] ![4,1,3,0,2] (by decide) (by decide),⟨1,by decide⟩,0),
    (permFromWords ![3,1,4,2,0] ![4,1,3,0,2] (by decide) (by decide),⟨4,by decide⟩,2),
    (permFromWords ![4,1,3,0,2] ![3,1,4,2,0] (by decide) (by decide),⟨1,by decide⟩,0),
    (permFromWords ![4,1,3,0,2] ![3,1,4,2,0] (by decide) (by decide),⟨4,by decide⟩,2)]

/-- The row images and affine coefficients used to form the eight matrices for 00011. -/
@[expose] def addresses00011 : Fin 8 → LocalActorAddress :=
  ![
    ⟨![0,1,2,3,4],1,0⟩,
    ⟨![0,1,2,3,4],4,2⟩,
    ⟨![2,1,0,4,3],1,0⟩,
    ⟨![2,1,0,4,3],4,2⟩,
    ⟨![3,1,4,2,0],1,0⟩,
    ⟨![3,1,4,2,0],4,2⟩,
    ⟨![4,1,3,0,2],1,0⟩,
    ⟨![4,1,3,0,2],4,2⟩]

theorem address00011_read (i : Fin 8) : (addresses00011 i).Agrees (actors00011 i) := by
  fin_cases i <;> (unfold LocalActorAddress.Agrees; decide)

private theorem exact00011 : ExactSectors 2 actors00011 := by
  intro a b
  rcases a with ⟨a,ha⟩
  rcases LegendrePairs.Order25.Lines.residues a with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (ha rfl)
  all_goals
    rcases LegendrePairs.Order25.Lines.residues b with rfl|rfl|rfl|rfl|rfl <;>
      decide +revert +kernel

private theorem inj00011 : Function.Injective actors00011 := by
  intro i j e
  exact (show ∀ i j : Fin 8, actors00011 i=actors00011 j → i=j by decide) i j e

/-- Index the full stabilizer of 00011 by its eight distinct changes of labels. -/
def idx00011 : Stabilizer Labels00011 ≃ Fin 8 :=
  stableEquivOfRoster 2 actors00011 inj00011 (exact_actor_roster 2 actors00011 exact00011)

theorem idx00011_actor (i : Fin 8) : (idx00011.symm i).val=actors00011 i :=
  stableEquivOfRoster_actor 2 actors00011 inj00011
    (exact_actor_roster 2 actors00011 exact00011) i

/-- Ordered pivots and their inverses for the eight rank calculations of profile 00011. -/
@[expose] def pivots00011 : Fin 8 → List (Fin 25 × Fin 45 × F) :=
  ![
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(15,7,4),(16,16,1),(18,18,1),(20,8,4),(21,17,1),(23,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(15,7,4),(16,16,1),(17,20,2),(18,18,1),(19,21,4),(20,8,4),(21,17,1),
        (23,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(13,20,2),(15,7,4),(16,16,1),(18,18,1),(20,8,4),(21,17,1),(23,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(13,20,2),(15,7,4),(16,16,1),(17,21,4),(18,18,1),(19,22,4),(20,8,4),
        (21,17,1),(23,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(12,20,4),(13,22,2),(15,7,4),(16,16,1),(17,25,4),(18,18,1),(20,8,4),
        (21,17,1),(22,30,4),(23,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(12,20,4),(13,22,2),(15,7,4),(16,16,1),(17,21,4),(18,18,1),(19,25,2),
        (20,8,4),(21,17,1),(23,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(12,20,4),(13,22,1),(15,7,4),(16,16,1),(17,25,4),(18,18,1),(20,8,4),
        (21,17,1),(22,30,4),(23,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),(9,13,4),
        (10,6,4),(11,15,1),(12,20,4),(13,22,1),(15,7,4),(16,16,1),(17,21,4),(18,18,1),(19,25,2),
        (20,8,4),(21,17,1),(23,19,1)]]

/-- Associate the verified eliminations to the corresponding stabilizer element of 00011. -/
def checked00011 (i : Fin 8) (s : List FlatStep)
    (ordered : s.map FlatStep.pivot=pivots00011 i)
    (h : FlatChecked ((addresses00011 i).matrix Labels00011) s) :
    CheckedProfileTicket Labels00011 (idx00011.symm i) (pivots00011 i) :=
  ⟨addresses00011 i,by rw [idx00011_actor]; exact address00011_read i,s,ordered,h⟩

theorem ordinary00011_from_tickets
    (tickets : ∀ i, CheckedProfileTicket Labels00011 (idx00011.symm i) (pivots00011 i)) :
    Nat.card (OrdinaryFibre (printedProfile 2)) = 12250 := by
  have h := checked_profile_average Labels00011 idx00011 pivots00011 tickets
  have n : (∑ i : Fin 8, (5:ℕ)^(25-(pivots00011 i).length)) = 98000 := by decide
  rw [n,read_printed_palette] at h
  exact Nat.mul_left_cancel (by decide : 0 < 8) h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
