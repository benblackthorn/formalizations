module

public import RFSVBasisTable
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

omit [Algebra ℂ B] [IsScalarTower ℂ ℂ[X] B] in
theorem specialize_smooth (x : B) : ContDiff ℂ 1 (fun ε => fibreCoords β ε x) := by
  apply contDiff_pi.mpr
  intro i
  exact (β.equivFun x i).contDiff_aeval 1

omit [Algebra ℂ B] [IsScalarTower ℂ ℂ[X] B] in
theorem table_smooth : ContDiff ℂ 1 (table β) := by
  rw [table_expansion]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have smooth : ContDiff ℂ 1 (tensor i j) := ContinuousLinearMap.contDiff _
  exact smooth.comp (specialize_smooth β (β i * β j))

omit [Algebra ℂ B] [IsScalarTower ℂ ℂ[X] B] in
/-- Joint control of the whole bilinear map, not separate directional
derivatives after evaluating the table on fixed columns. -/
theorem table_strict : HasStrictFDerivAt (table β) (fderiv ℂ (table β) 0) 0 :=
  (table_smooth β).hasStrictFDerivAt one_ne_zero

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
