module

public import BHC5BalanceTensor
public import BHP12TransposeRanks
public import BHT11AmplifyStatement
import BHT11FifthNamed

public section

namespace Butson
open SheetMeasure BHP3Rect.Numbered BHT11Amplify
open scoped ComplexConjugate

private theorem scaled {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) (h : Physical.Gram (fun i j => A j i)) :
    BHP12Block.back ((Fintype.card I : ℂ)⁻¹) A * A = 1 := by
  have ne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (Fintype.card I : ℂ)⁻¹ * ∑ j, A j k * conj (A j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [BHP12Block.back, Matrix.of_apply]
      ring
    _ = _ := by
      rw [h k i]
      by_cases e : i = k
      · rw [ite_eq_left e.symm, ite_eq_left e, inv_mul_cancel₀ ne]
      · rw [ite_eq_right (Ne.symm e), ite_eq_right e, mul_zero]

/-- The reindexed transposed matrix has the same full phase dimension.
The distinguished index is used to specialize the simultaneous full and dephased result. -/
theorem turned_full {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {K : Type} [Field K] (σ : K →+* ℂ) {A B : Matrix I I ℂ}
    (hA : Physical.Balanced A) (e : Equiv.Perm I)
    (eq : B = BHP12Block.turn e (Equiv.refl _) A) (o : I) (he : e o = o) :
    full σ B = Module.finrank K (rows σ A) := by
  have hB : Physical.Gram (fun i j => B j i) := by
    intro i k
    rw [eq]
    change (∑ j, A (e i) j * conj (A (e k) j)) =
      if i = k then (Fintype.card I : ℂ) else 0
    rw [hA.rows]
    simp only [Equiv.apply_eq_iff_eq]
  have ne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [BHT11FifthGap.Explicit.full_rows]
  exact (BHP12Block.ranks σ (inv_ne_zero ne) (scaled A hA.cols) (scaled _ hB)
    e (Equiv.refl _) eq o he rfl).1

end Butson
