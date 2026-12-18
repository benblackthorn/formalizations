module

public import ConductorDescent.Interval.Small.Eight.Catalogue
public import ConductorDescent.Interval.Small.Eight.Rotation
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.TriangleRows

/-!
# The identity coset at each nonidentity lag
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


omit [Group G] in
theorem positive_labels (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (legal : IsRow k A) (sum : rowSum A = 1) :
    (powerImage 105 (rowBag A)).card ≤ 2 := by
  rcases positive ho least size legal sum with ⟨a,_,eq⟩ | eq
  · rw [eq, ← Multiset.singleton_add]
    exact (labels_add _ _ _).trans (Nat.add_le_add (by simp [powerImage] : _ ≤ 1)
      (labels_cycle (by decide) (by decide : 7 ∣ 105) a))
  have sub : rowBag A ≤ cycleBag 5 (root 3) + cycleBag 5 (root 3 ^ 2) := by
    rw [← eq]
    exact (Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)
  have bound := labels_cycle (by decide) (by decide : 5 ∣ 105)
  exact (card_le_card (labels_mono 105 sub)).trans
    ((labels_add _ _ _).trans (Nat.add_le_add (bound _) (bound _)))

omit [Group G] in
theorem few (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (legal : IsRow k A) (sum : rowSum A = -1 ∨ rowSum A = 1) :
    (powerImage 105 (rowBag A)).card ≤ 3 := by
  rcases sum with neg | pos
  · obtain ⟨a,b,eq⟩ := Triangles.inventory ho (least.symm ▸ Nat.minFac_dvd k) size legal neg
    have sub : rowBag A ≤ cycleBag 3 1 + (cycleBag 3 a + cycleBag 3 b) := by
      rw [Triangles.triangle 1, one_mul, one_mul, Multiset.cons_add,
        Multiset.cons_add, Multiset.cons_add, zero_add, ← eq]
      exact Multiset.le_cons_self _ _
    have bound := labels_cycle (by decide) (by decide : 3 ∣ 105)
    exact (card_le_card (labels_mono 105 sub)).trans ((labels_add _ _ _).trans
      (Nat.add_le_add (bound _) ((labels_add _ _ _).trans (Nat.add_le_add (bound _) (bound _)))))
  exact (positive_labels ho least size legal pos).trans (by decide)

theorem lag (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ legendrePairs k G) (sa : rowSum A = -1 ∨ rowSum A = 1)
    (sb : rowSum B = -1 ∨ rowSum B = 1) (nt : t ≠ 1) :
    ((rowBag (correctedList A B t)).map (fun z => if z ^ 105 = 1 then z else 0)).sum = 0 := by
  by_cases neg : rowSum A = -1 ∧ rowSum B = -1
  · exact base_zero (Triangles.balanced_eight ho (least.symm ▸ Nat.minFac_dvd k)
      size (P := (A,B)) ⟨pair,neg⟩ t nt)
  have row := Interval.corrected_row (P := (A,B)) pair.1 pair.2.1 t
  apply base_coset_zero ho (letters_rowBag _ row) (Interval.corrected_zero pair nt)
  rcases sa with l | l
  · have r := sb.resolve_left (fun eq => neg ⟨l,eq⟩)
    exact (lag_labels ho.pos pair.1 pair.2.1 (few ho least size pair.1 (.inl l))
      (positive_labels ho least size pair.2.1 r) t).trans (by decide)
  exact (lag_labels ho.pos pair.1 pair.2.1 (positive_labels ho least size pair.1 l)
    (few ho least size pair.2.1 sb) t).trans (by decide)

end ConductorDescent.Interval.Small.EightSites
