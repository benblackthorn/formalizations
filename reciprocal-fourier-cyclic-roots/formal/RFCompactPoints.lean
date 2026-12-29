module

public import RFCompactPolynomial
public import RFSVFiniteKernel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open MvPolynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

variable {ι : Type*} (F : ι → MvPolynomial ι ℂ)

/-- This is a bijection on complex points, not an identification of
the quotient with a product of residue fields. -/
@[expose] noncomputable def characters : solutions F ≃ (CoordRing F →ₐ[ℂ] ℂ) where
  toFun := atSolution F
  invFun φ := ⟨position F φ, position_solution F φ⟩
  left_inv q := Subtype.ext (funext (atSolution_X F q))
  right_inv φ := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relations F) x
    change cls F p = x at hp
    rw [← hp]
    exact (atSolution_cls F ⟨_, position_solution F φ⟩ p).trans (read_position F φ p).symm

theorem support_finite [Module.Finite ℂ (CoordRing F)] :
    (solutions F).Finite := by
  let := characters_finite (A := CoordRing F)
  exact Set.finite_coe_iff.mp (Finite.of_injective (characters F) (characters F).injective)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
