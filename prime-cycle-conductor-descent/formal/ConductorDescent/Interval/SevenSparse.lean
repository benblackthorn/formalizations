module

public import ConductorDescent.Interval.SevenPlacement

/-!
# A slice of one or two letters has just one cube label

Otherwise each of the seven slices would need at least two labels.
The thirteen-place bound rules this out.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {S : Finset ℂ} {Y : Fin 7 → Multiset ℂ} {θ : ℂ} {u : Fin 7}

theorem cube_image_mono {U V : Multiset ℂ} (sub : U ≤ V) :
    powerImage 3 U ⊆ powerImage 3 V := by
  intro z hz
  exact Multiset.mem_toFinset.mpr
    (Multiset.mem_of_le (Multiset.map_le_map sub) (Multiset.mem_toFinset.mp hz))

private theorem total_cubes (nz : θ ≠ 0) (small : S.card ≤ 13)
    (letters : ∀ i, AllLetters 15 (Y i))
    (fit : ∀ i, ∀ a ∈ powerImage 3 (Y i), placeCube θ i a ∈ S) :
    ∑ i, (powerImage 3 (Y i)).card ≤ 13 := by
  let g (i : Fin 7) := (powerImage 3 (Y i)).image (placeCube θ i)
  have dis : (↑(univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint g := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z l r
    obtain ⟨a, ha, rfl⟩ := mem_image.mp l
    obtain ⟨b, hb, eq⟩ := mem_image.mp r
    exact ne ((index_by_fifth nz (fifth_label (letters i) ha) (fifth_label (letters j) hb)).mp
      (congrArg (· ^ 5) eq.symm))
  have sub : univ.biUnion g ⊆ S := by
    intro z hz
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact fit _ _ ha
  have bound := (card_le_card sub).trans small
  rw [card_biUnion dis] at bound
  simpa only [g, card_image_of_injective _ (placeCube_injective nz _)] using bound

theorem sparse (nz : θ ≠ 0) (small : S.card ≤ 13) (letters : ∀ i, AllLetters 15 (Y i))
    (fit : ∀ i, ∀ a ∈ powerImage 3 (Y i), placeCube θ i a ∈ S)
    (same : ∀ i j, (Y i).sum = (Y j).sum)
    (ne : Y u ≠ 0) (short : (Y u).card < 3) :
    ∃ a, powerImage 3 (Y u) = {a} := by
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero ne
  have hit : z ^ 3 ∈ powerImage 3 (Y u) :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz)
  have pos := card_pos.mpr ⟨_, hit⟩
  apply card_eq_one.mp
  by_contra long
  have each (i) : 2 ≤ (powerImage 3 (Y i)).card := by
    by_cases sub : Y u ≤ Y i
    · exact (show 2 ≤ (powerImage 3 (Y u)).card by omega).trans
        (card_le_card (cube_image_mono sub))
    have le := (cube_labels_needed (letters u) (letters i) short (same u i) sub).trans
      (card_union_le _ _)
    have := cubes_le (Y u)
    omega
  have low : 14 ≤ ∑ i, (powerImage 3 (Y i)).card := by
    simpa using sum_le_sum (s := univ) (fun i _ => each i)
  exact (by decide : ¬ 14 ≤ 13) (low.trans (total_cubes nz small letters fit))

end ConductorDescent.Interval.Triangles
