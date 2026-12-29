module

public import RFSVBasisEquiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

/-- The fixed rank-one coordinate tensor taking a column u to
(x,y) ↦ xᵢ yⱼ u. -/
@[expose] noncomputable def tensor (i j : Fin n) :
    Col n →L[ℂ] Col n →L[ℂ] Col n →L[ℂ] Col n :=
  (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (Col n) (Col n →L[ℂ] Col n)
    (ContinuousLinearMap.proj i)).comp
      (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (Col n) (Col n) (ContinuousLinearMap.proj j))

/-- All coefficients come from products in B in the given free basis. -/
@[expose] noncomputable def table (ε : ℂ) : Col n →L[ℂ] Col n →L[ℂ] Col n :=
  ∑ i, ∑ j, tensor i j (fibreCoords β ε (β i * β j))

omit [Algebra ℂ B] [IsScalarTower ℂ ℂ[X] B] in
theorem table_expansion :
    table β = fun ε => ∑ i, ∑ j, tensor i j (fibreCoords β ε (β i * β j)) := rfl

omit [Algebra ℂ B] [IsScalarTower ℂ ℂ[X] B] in
theorem table_apply (ε : ℂ) (x y : Col n) :
    table β ε x y = ∑ i, ∑ j, x i • y j • fibreCoords β ε (β i * β j) := by
  have evaluate (i j : Fin n) (u : Col n) : tensor i j u x y = x i • y j • u := rfl
  simp only [table, _root_.sum_apply, evaluate]

theorem table_mul (ε : ℂ) (x y : Col n) :
    fibreBasis β ε (table β ε x y) = fibreBasis β ε x * fibreBasis β ε y := by
  rw [table_apply]
  simp only [_root_.map_sum, _root_.map_smul, fibreBasis_specialize, _root_.map_mul]
  rw [fibreBasis_apply, fibreBasis_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
