module

public import RFT41ProductTangent

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Deletion Compactness Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L) (d : I)
  {S : Type*} [CommRing S] [Algebra ℂ S]

variable {ε : ℂ}

/-- Rescale a weighted solution to solve the moving product equations. -/
noncomputable abbrev forward (hj : P.j ≠ d) (ε : ℂ)
    (x : Point (P.equations (weights P d ε)) S) : Point (moving P d ε) S :=
  ⟨rescale P d ε x.val, fun q => by rw [row_eval P d hj, x.property, smul_zero]⟩

/-- Undo the distinguished rescaling on a moving solution. -/
noncomputable abbrev backward (hj : P.j ≠ d) (he : ε ≠ 0)
    (x : Point (moving P d ε) S) : Point (P.equations (weights P d ε)) S := by
  refine ⟨rescale P d ε⁻¹ x.val, fun q => ?_⟩
  have h := row_eval P d hj ε (rescale P d ε⁻¹ x.val) q
  rw [rescale_twice P d (mul_inv_cancel₀ he), x.property] at h
  by_cases hq : q = Sum.inr d
  · rw [ite_eq_left hq] at h
    have g := congrArg (fun a : S => ε⁻¹ • a) h
    simpa only [smul_zero, smul_smul, inv_mul_cancel₀ he, one_smul] using g.symm
  · rw [ite_eq_right hq, one_smul] at h
    exact h.symm

/-- The changes of coordinate make sense over nonreduced algebras too. -/
noncomputable abbrev onPoints (hj : P.j ≠ d) (he : ε ≠ 0)
    (A : Type*) [CommRing A] [Algebra ℂ A] :
    Point (P.equations (weights P d ε)) A ≃ Point (moving P d ε) A where
  toFun := forward P d hj ε
  invFun := backward P d hj he
  left_inv x := Subtype.ext (rescale_twice P d (inv_mul_cancel₀ he) x.val)
  right_inv x := Subtype.ext (rescale_twice P d (mul_inv_cancel₀ he) x.val)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
