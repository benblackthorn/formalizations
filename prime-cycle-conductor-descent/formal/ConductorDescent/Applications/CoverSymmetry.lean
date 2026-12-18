module

public import ConductorDescent.Applications.DifferenceCounts
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring

/-!
# Crossing the endpoints of four representations

For four upper sites with the same difference d, all pairwise
differences of those sites occur after shifting by d. Both
orders occur, so the seven sites from Cauchy–Davenport also
lie in the reflected support.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset
open scoped Pointwise

variable {S T D E : Finset (ZMod 29)} {d : ZMod 29}

/-- Positions whose reflections in d belong to the same set. -/
@[expose]
def symmetricPart (D : Finset (ZMod 29)) (d : ZMod 29) : Finset (ZMod 29) :=
  D.filter fun i => d + d - i ∈ D

theorem column_count (S T : Finset (ZMod 29)) (d : ZMod 29) :
    differenceCount S T d = (S.filter fun i => i - d ∈ T).card := by
  apply card_bij' (fun p _ => p.1) (fun i _ => (i, i - d))
  · intro p hp
    obtain ⟨⟨ha, hb⟩, he⟩ := mem_differenceFibre.mp hp
    exact mem_filter.mpr ⟨ha, by rwa [← he, sub_sub_cancel]⟩
  · intro i hi
    exact mem_differenceFibre.mpr ⟨mem_filter.mp hi, sub_sub_cancel _ _⟩
  · intro p hp
    rw [← (mem_differenceFibre.mp hp).2, sub_sub_cancel]
  exact fun _ _ => rfl

theorem many (h : 4 ≤ differenceCount S T d) :
    7 ≤ (symmetricPart (differenceSet S T) d).card := by
  let A := S.filter fun i => i - d ∈ T
  rw [column_count] at h
  have hn : A.Nonempty := card_pos.mp (by change 0 < (S.filter _).card; omega)
  have hp := ZMod.cauchy_davenport (by decide : Nat.Prime 29) hn
    (show (-A).Nonempty from hn.neg)
  rw [card_neg] at hp
  have hs : 4 ≤ A.card := h
  refine le_trans (show 7 ≤ (A + -A).card by omega)
    (card_le_card_of_injOn (fun x => x + d) ?_ (fun _ _ _ _ h => add_right_cancel h))
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_neg.mp hv
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hu
  obtain ⟨h₃, h₄⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_differenceSet.mpr ⟨_, h₄, _, h₁, by ring⟩,
    mem_differenceSet.mpr ⟨_, h₂, _, h₃, by ring⟩⟩

theorem compare (D E : Finset (ZMod 29)) (d : ZMod 29) :
    (symmetricPart D d).card ≤ (symmetricPart E d).card + 2 * (D \ E).card := by
  let f : ZMod 29 → ZMod 29 := fun i => d + d - i
  have hs : symmetricPart D d ⊆ symmetricPart E d ∪ ((D \ E) ∪ (D \ E).image f) := by
    intro i hi
    obtain ⟨hx, hy⟩ := mem_filter.mp hi
    by_cases h₁ : i ∈ E
    · by_cases h₂ : f i ∈ E
      · exact mem_union_left _ (mem_filter.mpr ⟨h₁, h₂⟩)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨f i, mem_sdiff.mpr ⟨hy, h₂⟩, sub_sub_cancel _ _⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hx, h₁⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

end ConductorDescent.ThinProducts
