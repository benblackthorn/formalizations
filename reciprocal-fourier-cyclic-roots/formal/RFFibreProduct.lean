module

public import RFFibreLocal
public import RFSVFiniteProduct

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open MvPolynomial Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι : Type*} (F : ι → MvPolynomial ι ℂ)

open FiniteFibre

variable (Z : Finset (ι → ℂ)) (hz : ∀ z, z ∈ Z ↔ z ∈ solutions F)

/-- Identify a prescribed solution set with the common polynomial zeros. -/
noncomputable abbrev inputs : Z ≃ solutions F where
  toFun z := ⟨z.val, (hz z.val).mp z.property⟩
  invFun z := ⟨z.val, (hz z.val).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hz in
theorem local_product [Module.Finite ℂ (CoordRing F)] :
    Nonempty (CoordRing F ≃ₐ[ℂ] OriginalFactors F Z) := by
  classical
  obtain ⟨a, _⟩ := artin_product (A := CoordRing F)
  let e : Z ≃ (CoordRing F →ₐ[ℂ] ℂ) := (inputs F Z hz).trans (characters F)
  have h (z : Z) : Nonempty (PointFactor F z.val ≃ₐ[ℂ] AtCharacter (e z)) := by
    obtain ⟨d, _⟩ := localization F ⟨z.val, (hz z.val).mp z.property⟩
    exact ⟨d⟩
  let b := (AlgEquiv.piCongrLeft ℂ
    (fun χ : CoordRing F →ₐ[ℂ] ℂ => AtCharacter χ) e).symm
  exact ⟨(a.trans b).trans (AlgEquiv.piCongrRight fun z => (Classical.choice (h z)).symm)⟩

include hz in
theorem total_length [Module.Finite ℂ (CoordRing F)] :
    (∀ q ∈ Z, Module.Finite ℂ (PointFactor F q)) ∧
    Module.finrank ℂ (CoordRing F) = ∑ q ∈ Z, FreeBasis.pointLength F q := by
  obtain ⟨e⟩ := local_product F Z hz
  obtain ⟨he, ht⟩ := FreeBasis.roster_length F Z (Module.Finite.equiv e.toLinearEquiv)
  exact ⟨he, e.toLinearEquiv.finrank_eq.trans ht⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
