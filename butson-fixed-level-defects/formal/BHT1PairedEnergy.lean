module

public import BHT1DiagonalRanks
public import BHC5TraceQuadratic
public import BHC5ChartSecant
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

public section

/- Curvature on the actual paired derivative. The only immersion used
   here is that of the original action in the given local coordinates. -/
namespace Butson.TensorScale.Local

open scoped ComplexConjugate
open Butson.SheetMeasure

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Entrywise differential of the paired action from the original entry differentials. -/
@[expose] noncomputable def pairedJet (X : ι → ι → V →L[ℝ] ℂ) (p q : ι × ι) : V →L[ℝ] ℂ :=
  (1 : Matrix ι ι ℂ) p.1 q.1 • Complex.conjCLE.toContinuousLinearMap.comp (X p.2 q.2) +
  conj ((1 : Matrix ι ι ℂ) p.2 q.2) • X p.1 q.1

theorem paired_diff (A : G →* Matrix ι ι ℂ) (ψ : V → G) (base : ψ 0 = 1)
    (X : ι → ι → V →L[ℝ] ℂ)
    (dX : ∀ i j, HasFDerivAt (fun y => A (ψ y) i j) (X i j) 0)
    (p q : ι × ι) :
    HasFDerivAt (fun y => pairAction A (ψ y) p q) (pairedJet X p q) 0 := by
  have h : HasFDerivAt (fun y => conj (A (ψ y) p.2 q.2))
      (Complex.conjCLE.toContinuousLinearMap.comp (X p.2 q.2)) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (0 : V) (dX p.2 q.2)
  have m := (dX p.1 q.1).mul h
  simp only [base,map_one] at m
  exact m

theorem curvature_of_frame (X : ι → ι → V →L[ℝ] ℂ)
    (frame : ∀ x, energy (chartLinear (pairedJet X) x) = ‖x‖^2) (v : V) :
    curvature (chartLinear (pairedJet X) v) =
      (1 / (2 * (Fintype.card (ι × ι) : ℝ))) * ‖v‖ ^ 2 := by
  rw [curvature,frame]
  ring

end Butson.TensorScale.Local
