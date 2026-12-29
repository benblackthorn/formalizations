module

public import BHC5RowDual
public import BHC5Rectangle
public import BHP3OrderedCells

import BHC5RowIncidence

public section

/-! The original ordered complex row equation is the fixed equation
for the normalized rectangle on exactly the same labelled entries. -/

noncomputable section
open BHP3Rect
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Physical

variable {I : Type} [Fintype I]

/-- Read a phase matrix as a vector indexed by ordered pairs. -/
@[expose] def vector (Y : Matrix I I ℂ) : I × I → ℂ := fun p => Y p.1 p.2

/-- Contribution from the second row to the weighted row difference. -/
@[expose] def other (H Y : Matrix I I ℂ) (i k : I) : ℂ :=
  ∑ l, H i l * conj (H k l) * Y k l

theorem applied (H Y : Matrix I I ℂ) (i j : I) :
    (rectangle H).mulVec (vector Y) (i,j) = synthRow H i (other H Y i) j := by
  change (∑ p : I × I, rectangle H (i,j) p * vector Y p) = _
  rw [Fintype.sum_prod_type, synthRow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [other, rectangle, Matrix.of_apply, vector, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

theorem read_eq (H Y : Matrix I I ℂ) :
    Y ∈ Numbered.rows (RingHom.id ℂ) H ↔
      ∀ i, readRow H i (fun j => Y i j) = other H Y i := by
  rw [Cyclo.all_rows]
  change (∀ i k, (∑ j, H i j * conj (H k j) * (Y i j - Y k j)) = 0) ↔ _
  refine forall_congr' (fun i => ?_)
  rw [funext_iff]
  refine forall_congr' (fun k => ?_)
  simp only [readRow, other, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]

theorem row_fixed [DecidableEq I] [Nonempty I] {H : Matrix I I ℂ} (h : Balanced H)
    (Y : Matrix I I ℂ) :
    Y ∈ Numbered.rows (RingHom.id ℂ) H ↔ (rectangle H).mulVec (vector Y) = vector Y := by
  rw [read_eq]
  constructor
  · intro hy
    funext p
    rcases p with ⟨i,j⟩
    rw [applied, ← hy i]
    exact congrFun (synth_read h i (fun l => Y i l)) j
  · intro hy i
    have eq : synthRow H i (other H Y i) = fun j => Y i j := by
      funext j
      exact (applied H Y i j).symm.trans (congrFun hy (i,j))
    rw [← eq, read_synth h]

end Butson.SheetMeasure.Physical
end
