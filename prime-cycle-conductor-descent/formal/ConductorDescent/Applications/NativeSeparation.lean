module

public import ConductorDescent.Applications.NativeSorted
public import ConductorDescent.Applications.NativeHalf
public import ConductorDescent.Applications.NativeRoster

/-!
# Excluding all pairs in a checked bank

The forward projection detects the opposite of any paired row.
Strict sorting also ensures that the row list contains no duplicates.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog SignedKeys

/-- Tests for the 57 row bits and the two 81-bit histogram projections. -/
@[expose]
def sorted (w : ℕ) (b : Bank) : Bool :=
  checks (plane b) (half b false) (half b true) 57 81 w &&
    untied (half b false) (half b true) 81 w

/-- The set obtained by reading the first w row positions. -/
@[expose]
def rows (b : Bank) (w : ℕ) : Finset Word := (Finset.range w).image (row b)

variable {b : Bank} {i j w : ℕ}

theorem row_injective (hw : w ≤ width) (hs : sorted w b = true)
    (hv : ∀ i < w, Valid b i) : Set.InjOn (row b) ↑(Finset.range w) := by
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hi'' := hv i hi'
  have hj'' := hv j hj'
  rw [sorted, Bool.and_eq_true] at hs
  apply (ordered_of_checks hw hs.1).injective hi' hj'
  apply same_stamp hi''.1 hj''.1
  · intro t ht
    rw [plane_bit hi'' ht, plane_bit hj'' ht, he]
  · exact same_half hi'' hj'' he false
  exact same_half hi'' hj'' he true

private theorem opposite_rank (hi : Valid b i) (hj : Valid b j)
    (h : Paired (row b i) (row b j)) :
    value (half b false) 81 i = value (half b true) 81 j :=
  rank_congr fun t _ => complement hi hj h t

theorem separated (hw : w ≤ width) (hs : sorted w b = true)
    (hv : ∀ i < w, Valid b i) : Separated (rows b w) := by
  intro u hu v hv' hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv'
  rw [Finset.mem_range] at hi hj
  rw [sorted, Bool.and_eq_true] at hs
  obtain ⟨hc, ht⟩ := hs
  exact untied_ne hw ht hi ((ordered_of_checks hw hc).opposite hw hi hj
    (opposite_rank (hv i hi) (hv j hj) hp)
    (opposite_rank (hv j hj) (hv i hi) (paired_swap hp)).symm)

end ConductorDescent.Nineteen.Columns
