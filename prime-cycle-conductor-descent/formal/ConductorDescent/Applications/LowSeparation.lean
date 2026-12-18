module

public import ConductorDescent.Applications.LowWindow
public import ConductorDescent.Applications.LowOpposite
public import ConductorDescent.Applications.NativeSeparation

/-!
# No coupled low rows in a sorted bank

The modular opposite projection has the same lengths as in the
native comparison. Thus the same signed ordering test certifies
distinct rows and excludes any complementary pair.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- Tests for the 57 row bits and the two 81-bit histogram projections. -/
@[expose]
def ordered (w : ℕ) (b : Bank) : Bool :=
  checks (plane b) (sample b false) (sample b true) 57 81 w &&
    untied (sample b false) (sample b true) 81 w

variable {b : Bank} {i j w : ℕ}

theorem row_injective (hw : w ≤ width) (hs : ordered w b = true)
    (hv : ∀ i < w, Valid b i) : Set.InjOn (row b) ↑(Finset.range w) := by
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hi'' := hv i hi'
  have hj'' := hv j hj'
  rw [ordered, Bool.and_eq_true] at hs
  apply (ordered_of_checks hw hs.1).injective hi' hj'
  apply same_stamp hi''.1 hj''.1
  · intro t ht
    rw [plane_bit hi'' ht, plane_bit hj'' ht, he]
  · exact equal_sample hi'' hj'' he false
  exact equal_sample hi'' hj'' he true

private theorem opposite_rank (hi : Valid b i) (hj : Valid b j)
    (h : Coupled (row b i) (row b j)) :
    value (sample b false) 81 i = value (sample b true) 81 j :=
  rank_congr fun t _ => paired_sample hi hj h t

theorem separated (hw : w ≤ width) (hs : ordered w b = true)
    (hv : ∀ i < w, Valid b i) : Separated (rows b w) := by
  intro u hu v hv' hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv'
  rw [Finset.mem_range] at hi hj
  rw [ordered, Bool.and_eq_true] at hs
  obtain ⟨hc, ht⟩ := hs
  exact untied_ne hw ht hi ((ordered_of_checks hw hc).opposite hw hi hj
    (opposite_rank (hv i hi) (hv j hj) hp)
    (opposite_rank (hv j hj) (hv i hi) hp.swap).symm)

end ConductorDescent.Nineteen.Low.Check
