module

public import BHC5TowerLevel

public import BHT1CurveOperand
public import BHT4UnitaryCarrier
public import BHC5CurveRows
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/- Ordered eigenvalues for the ordinary moments in Corollary 5. -/
open Filter BHP3Rect BHT4Block.Physical
open scoped Topology
namespace Butson.SheetMeasure.CurveOrdered

section Ordered
open BHP3Rect.Gauss

export Butson.SheetMeasure.Physical (Word)

/-- Ordinary tensor powers with a Fourier factor in every tensor position. -/
@[expose] noncomputable def tower (q r : ℕ) (χ : Phase ℂ) (ξ : ℂ) :
    Matrix (Word q r) (Word q r) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r,
    (seedInput χ (i t).1 (j t).1 * ξ ^ ((i t).2 * (j t).2).val)

end Ordered

/-- Group dimension computed directly from curve velocities in its matrix image. -/
@[expose] noncomputable def directSize (H : Subgroup Full) : ℕ :=
  Butson.TensorScale.Curve.dimension (BHT4Block.Physical.carrier H)

/-- Leading coefficient of the dephased rational share for every choice of anchor words. -/
@[expose] def rationalShare {I : ℕ → Type} [∀ r, Fintype (I r)] (c g : ℕ) (b : ℝ)
    (M : ∀ r, Matrix (I r) (I r) ℂ) : Prop :=
  ∀ a : ∀ r, I r,
    Tendsto (fun r : ℕ =>
      (r : ℝ) ^ (((g : ℝ) - (c : ℝ)) / 2) *
        (((CurveRows.defects (M r) (a r)).2 : ℝ) /
         ((CurveRows.defects (M r) (a r)).1 : ℝ))) atTop (𝓝 b)

end Butson.SheetMeasure.CurveOrdered
