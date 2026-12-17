module

public import PSFlatData
import PSRare

/-! Sizes and affine span of the coordinate example. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n k r : ℕ}

private theorem card_initialFlat (hkn : k ≤ n) : (initialFlat n k).card = 2 ^ k := by
  rw [← cube_size k]
  apply Finset.card_bij (fun x _ (i : Fin k) => x (Fin.castLE hkn i))
  · exact fun _ _ => Finset.mem_univ _
  · intro x hx y hy h
    funext i
    rcases lt_or_ge i.val k with hi | hi
    · exact congrFun h ⟨i.val, hi⟩
    · exact ((Finset.mem_filter.mp hx).2 i hi).trans ((Finset.mem_filter.mp hy).2 i hi).symm
  · intro x _
    refine ⟨fun i => if hi : i.val < k then x ⟨i.val, hi⟩ else 0, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => dite_eq_right (not_lt.mpr hi)⟩
    · exact funext fun i => dite_eq_left i.isLt

theorem single_mem_extendedFlat (k : ℕ) (i : Fin n) (hi : i.val < r) :
    Pi.single i 1 ∈ extendedFlat n k r := by
  rcases lt_or_ge i.val k with hik | hik
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    intro j hj
    have hij : i < j := Nat.lt_of_lt_of_le hik hj
    exact Pi.single_eq_of_ne hij.ne' _
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hi⟩, rfl⟩)

private theorem extendedFlat_finrank_ge (k : ℕ) (hrn : r ≤ n) :
    r ≤ Module.finrank F (sideDirections (extendedFlat n k r) 0) := by
  let e := Fin.castLEEmb hrn
  have hind : LinearIndependent F (fun i : Fin r => (Pi.single (e i) 1 : V n)) :=
    (Pi.linearIndependent_single_one (Fin n) F).comp e e.injective
  refine ((finrank_span_eq_card hind).trans (Fintype.card_fin r)).ge.trans ?_
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨_, single_mem_extendedFlat k (e i) (r := r) i.isLt⟩, sub_zero _⟩

/-- The coordinate flat has 2^k points. Its sum with the enlarged set contains the origin
and the first r unit vectors, so the affine dimension is at least r. -/
theorem flat_geometry : FlatGeometry := by
  intro n k r hkr hrn
  have hcard := card_initialFlat (hkr.trans hrn)
  have hsub : initialFlat n k ⊆ extendedFlat n k r := Finset.subset_union_left
  have hzero : (0 : V n) ∈ initialFlat n k := by simp [initialFlat]
  refine ⟨hcard, hcard.ge.trans (Finset.card_le_card hsub), 0, hzero, 0, hsub hzero, ?_⟩
  exact (extendedFlat_finrank_ge k hrn).trans (Submodule.finrank_mono le_sup_right)

end PolynomialSums
