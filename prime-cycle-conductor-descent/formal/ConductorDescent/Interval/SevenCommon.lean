module

public import ConductorDescent.Interval.SevenSparse
public import ConductorDescent.Interval.SevenCross
import ConductorDescent.Boundary.Slices

/-!
# All seven slices contain a common shortest slice

A single exceptional slice would supply the four outside positions
of a pentagon and the six other slices would supply the six outside
positions of a heptagon. Their crossing lies at the missing label in
the exceptional slice.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {S : Finset ℂ} {Y : Fin 7 → Multiset ℂ} {X : Multiset ℂ}
  {θ a : ℂ} {u : Fin 7}

private theorem impossible_slice (h : Restricted S) (nz : θ ≠ 0)
    (letters : ∀ i, AllLetters 15 (Y i))
    (fit : ∀ i, ∀ z ∈ powerImage 3 (Y i), placeCube θ i z ∈ S)
    (ha : a ^ 5 = 1) (j : Fin 7)
    (other : ∀ i, i ≠ j → a ∈ powerImage 3 (Y i))
    (outside : 4 ≤ ((powerImage 3 (Y j)).erase a).card) : False := by
  let A := (univ.erase j).image (fun i => placeCube θ i a)
  let B := ((powerImage 3 (Y j)).erase a).image (placeCube θ j)
  have sa : A ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact fit _ _ (other i (mem_erase.mp hi).1)
  have sb : B ⊆ S := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact fit _ _ (mem_erase.mp hb).2
  have ca : 6 ≤ A.card := by
    have inj : Function.Injective (fun i => placeCube θ i a) := fun i k eq =>
      (index_by_fifth nz ha ha).mp (congrArg (· ^ 5) eq)
    dsimp only [A]
    rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ _)]
    decide
  have cb : 4 ≤ B.card := by
    dsimp only [B]
    rw [card_image_of_injective _ (placeCube_injective nz j)]
    exact outside
  refine h.no_cross (a := placeCube θ j a ^ 7) (b := placeCube θ j a ^ 5) sa sb ca cb ?_ ?_
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact ⟨(label_by_seventh nz ha ha).mpr rfl,
      fun e => (mem_erase.mp hi).1 ((index_by_fifth nz ha ha).mp e)⟩
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    have low := fifth_label (letters j) (mem_erase.mp hb).2
    exact ⟨(index_by_fifth nz low ha).mpr rfl,
      fun e => (mem_erase.mp hb).1 ((label_by_seventh nz low ha).mp e)⟩

theorem common_seven (h : Restricted S) (nz : θ ≠ 0) (sub : ∀ z ∈ X, (θ * z) ^ 3 ∈ S)
    (letters : ∀ i, AllLetters 15 (Y i))
    (same : ∀ i j, (Y i).sum = (Y j).sum)
    (parts : X = ∑ i, (Y i).map (fun z => rotation i * z))
    (small : X.card ≤ 18) (repeats : X.card = 18 → ¬ X.Nodup) :
    ∃ u, ∀ i, Y u ≤ Y i := by
  obtain ⟨u, _, hu⟩ := exists_min_image univ (fun i => (Y i).card) univ_nonempty
  refine ⟨u, ?_⟩
  by_cases empty : Y u = 0
  · simp [empty]
  have least (i) := hu i (mem_univ i)
  have lower : 7 * (Y u).card ≤ X.card := by
    rw [weight_of_slices _ _ parts]
    simpa using sum_le_sum (s := univ) (fun i _ => least i)
  have short : (Y u).card < 3 := by omega
  have fit := placed parts sub
  obtain ⟨a, single⟩ := sparse nz h.1 letters fit same empty short
  have hit : a ∈ powerImage 3 (Y u) := single ▸ mem_singleton_self _
  intro j
  by_contra miss
  have others (i) (ne : i ≠ j) : a ∈ powerImage 3 (Y i) := by
    refine cube_image_mono ?_ hit
    by_contra mi
    exact ne (at_most_one letters same parts small repeats least short single mi miss)
  exact impossible_slice h nz letters fit (fifth_label (letters u) hit) j others
    (four_outside single (cube_labels_needed (letters u) (letters j) short (same u j) miss))

end ConductorDescent.Interval.Triangles
