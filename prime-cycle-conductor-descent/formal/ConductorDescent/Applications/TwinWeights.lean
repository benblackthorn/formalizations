module

public import ConductorDescent.Applications.TwinChoices

/-!
# Separating multiplicities one and two

The difference of two masks has its signs on the
symmetric difference. If their cardinalities are four
and five, the positive sites form the smaller half.
-/

public section

namespace ConductorDescent.Twin

open Triples

/-- Sites belonging to just one of the sets. -/
@[expose]
def single (D W : Part) := (D \ W) ∪ (W \ D)

variable {A X D W L : Part}

theorem ink_union (h : Disjoint A X) : ink (A ∪ X) = ink A + ink X := by
  funext i
  have hh : i ∈ A → i ∉ X := fun hi => Finset.disjoint_left.mp h hi
  by_cases ha : i ∈ A
  · simp [ink, ha, hh ha]
  simp [ink, ha]

theorem simple_signs (h : Disjoint A X) : Signs (A ∪ X) (ink A - ink X) := by
  constructor
  · intro i hi
    rcases Finset.mem_union.mp hi with ha | hx
    · exact .inl (by simp [ink, ha, Finset.disjoint_left.mp h ha])
    exact .inr (by simp [ink, hx, Finset.disjoint_right.mp h hx])
  intro i hi
  simp only [Finset.mem_union, not_or] at hi
  simp [ink, hi.1, hi.2]

theorem weighted (D W : Part) : weight (single D W) (D ∩ W) = ink D + ink W := by
  funext i
  by_cases hd : i ∈ D <;> by_cases hw : i ∈ W <;> simp [weight, single, ink, hd, hw]
  decide

theorem difference (D W : Part) : Signs (single D W) (ink D - ink W) := by
  constructor <;> intro i hi <;> by_cases hd : i ∈ D <;> by_cases hw : i ∈ W <;>
    simp [ink, single, hd, hw] at *

private theorem positive_diff (D W : Part) : positive (ink D - ink W) = D \ W := by
  ext i
  rw [positive, Finset.mem_filter]
  by_cases hd : i ∈ D <;> by_cases hw : i ∈ W <;> simp [ink, hd, hw] <;> decide

theorem signs_size (hd : D.card = 4) (hw : W.card = 5) :
    (single D W).card + 2 * (D ∩ W).card = 9 ∧
    (positive (ink D - ink W)).card = (single D W).card / 2 := by
  have he : Disjoint (D \ W) (W \ D) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    exact fun _ h g => h.2 g.1
  have hl := Finset.card_sdiff_add_card_inter D W
  have hr := Finset.card_sdiff_add_card_inter W D
  rw [Finset.inter_comm] at hr
  rw [positive_diff, single, Finset.card_union_of_disjoint he]
  omega

theorem weighted_disjoint (h : Disjoint L D) (g : Disjoint L W) :
    Disjoint L (single D W) ∧ Disjoint L (D ∩ W) ∧ Disjoint (single D W) (D ∩ W) := by
  simp only [Finset.disjoint_left, single, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff] at *
  exact ⟨fun _ hi hh => hh.elim (fun x => h hi x.1) (fun x => g hi x.1),
    fun _ hi hh => h hi hh.1, fun _ hi hh => hi.elim (fun x => x.2 hh.2) (fun x => x.2 hh.1)⟩

end ConductorDescent.Twin
