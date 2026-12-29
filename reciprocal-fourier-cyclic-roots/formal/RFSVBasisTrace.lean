module

public import RFSVBasisTable
public import RFSVMarkedSelectedFactor

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

variable {A D : Type*} [CommRing A] [Algebra ℂ A] [CommRing D] [Algebra ℂ D]

theorem split_trace (ε : ℂ) (E : AtLevel ε B ≃ₐ[ℂ] A × D) (c : Col n)
    (hc : table β ε c c = c)
    (hon : IsUnit (E (fibreBasis β ε c)).1) (hoff : IsUnit (1 - (E (fibreBasis β ε c)).2)) :
    Module.Finite ℂ A ∧
      LinearMap.trace ℂ (Col n) (table β ε c).toLinearMap = (Module.finrank ℂ A : ℂ) := by
  let φ := (fibreBasis β ε).trans E.toLinearEquiv
  have hm (x y : Col n) : φ (table β ε x y) = φ x * φ y := by
    change E (fibreBasis β ε (table β ε x y)) = E (fibreBasis β ε x) * E (fibreBasis β ε y)
    rw [table_mul, _root_.map_mul]
  exact trace_of_selected_factor (table β ε) φ hm c hc hon hoff

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
