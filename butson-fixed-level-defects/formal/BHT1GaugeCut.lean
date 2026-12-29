module

public import BHC5BalanceTensor
public import BHP3OrderedCells
public import BHLinearDephase

public section

/- gauge_in puts row and column phases in the tangent space. Anchoring
   one row and one column removes 2n − 1 dimensions, as shown in remove. -/
noncomputable section
open BHP3Rect Butson.LinearDephase
open Butson.SheetMeasure.Physical (Balanced)
open scoped ComplexConjugate
namespace Butson.TensorScale.Literal.GaugeCut

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {H : Matrix I I ℂ}

theorem gauge_in (g : Balanced H) (σ : K →+* ℂ) :
    Butson.LinearDephase.gauge I K ≤ Numbered.rows σ H := by
  rintro M ⟨r, c, rfl⟩ i k ne
  have h : (∑ j, H i j * conj (H k j)) = 0 := by
    simpa only [ite_eq_right ne] using g.rows i k
  calc
    _ = (∑ j, H i j * conj (H k j)) * (σ (r i) - σ (r k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [stripe, Matrix.of_apply, map_add]
      ring
    _ = 0 := by rw [h, zero_mul]

theorem remove (g : Balanced H) (σ : K →+* ℂ) (a : I) :
    (Module.finrank K ↥(Numbered.rows σ H ⊓ anchored K a) : ℝ) =
      (Module.finrank K (Numbered.rows σ H) : ℝ) - (2 * (Fintype.card I : ℝ) - 1) := by
  let : Nonempty I := ⟨a⟩
  have pos : 1 ≤ 2 * Fintype.card I :=
    Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < 2) Fintype.card_pos)
  have cut := (tangent_finrank a _ (gauge_in g σ)).1
  rw [cut, Nat.cast_add, Nat.cast_sub pos, Nat.cast_mul, Nat.cast_one]
  norm_num

end Butson.TensorScale.Literal.GaugeCut

end
