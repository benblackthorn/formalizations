module

public import BHChartProjectionOpeningStatement

import BHChartProjectionDecode
import BHStraightSolution
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base atFirst)
open BHStraight (generator)

/- Restricting to rational inputs sets the second half of the unknowns equal to zero. -/
private def insertRat (x : Positions interior → ℚ) (p : Bool × Positions interior) : ℚ :=
  if p.1 then 0 else x p.2

private theorem stacked_eq (x : Positions interior → ℚ) :
    (doubledOn interior).mulVec (insertRat x) = stacked.mulVec x := by
  funext r
  rcases r with ⟨b,p,s⟩
  cases b <;> simp [doubledOn, stacked, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    insertRat]

private def rational (x : Positions interior → ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun i j => if h : interior (i,j) then x ⟨(i,j),h⟩ else 0

private theorem rational_on (x : Positions interior → ℚ) (p : Positions interior) :
    rational x p.val.1 p.val.2 = x p := by
  simp [rational, p.property]

private theorem insert_eval (x : Positions interior → ℚ) (i j : Fin 6) :
    Complex.ofRealHom (decode interior (insertRat x) i j) =
      Rat.castHom ℂ (rational x i j) := by
  by_cases h : interior (i,j) <;> simp [decode, rational, value, insertRat, h]

private theorem stacked_iff (x : Positions interior → ℚ) :
    stacked.mulVec x = 0 ↔ rational x ∈ atFirst (Rat.castHom ℂ) base 0 := by
  rw [← stacked_eq, doubled_iff]
  simp only [atFirst, BHPrintedPair.P8.rows, Set.mem_ofPred_eq, insert_eval]
  have col : ∀ i, rational x i 0 = 0 := fun _ => by simp [rational, interior]
  have row : ∀ j, rational x 0 j = 0 := fun _ => by simp [rational, interior]
  simp only [col, row, and_true, implies_true]

private def line (p : Positions interior) : ℚ := generator p.val.1 p.val.2

private theorem line_ne : line ≠ 0 := by
  intro h
  have e : generator 2 3 = 0 := congrFun h ⟨(2,3), by decide⟩
  exact one_ne_zero (BHStraight.answer.1.symm.trans e)

private theorem line_ker : line ∈ LinearMap.ker stacked.mulVecLin := by
  have hg := (BHStraight.answer.2.1 generator).mpr ⟨1, (one_smul ℚ generator).symm⟩
  have e : rational line = generator := by
    ext i j
    by_cases hi : i = 0
    · subst i
      simp [rational, interior, hg.2.2]
    by_cases hj : j = 0
    · subst j
      simp [rational, interior, hg.2.1]
    simp [rational, interior, hi, hj, line]
  exact (stacked_iff line).mpr (e.symm ▸ hg)

private theorem stacked_kernel :
    LinearMap.ker stacked.mulVecLin = Submodule.span ℚ {line} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c,eq⟩ := (BHStraight.answer.2.1 _).mp ((stacked_iff x).mp hx)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    funext p
    rw [← rational_on x p, eq]
    rfl
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr line_ker)

theorem stacked_rank : stacked.rank = 24 := by
  have t := stacked.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, stacked_kernel, finrank_span_singleton line_ne,
    Module.finrank_fintype_fun_eq_card, show Fintype.card (Positions interior) = 25 by
      decide +kernel] at t
  omega

end BHChartProjection
end
