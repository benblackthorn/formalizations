module

public import RFT41ProductScale

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Deletion Compactness Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L) (d : I)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Only the gauge coefficient differs among the old letters. Every
original tangent vector kills that change. -/
theorem tangent_eval (hj : P.j ≠ d) (ε : ℂ) (v : P.J → S) (k : P.K) :
    form L (direction P.j) (P.invs (rescale P d ε v)) (P.b k) =
      form L (weights P d ε) (P.invs v) (P.b k) := by
  rw [form_apply, form_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = d
  · rw [h, scale_y, smul_smul, new_weight P d hj]
    simp only [direction, ite_eq_right (Ne.symm hj), sub_zero, one_mul]
    rw [mul_comm]
  by_cases e : i = P.j
  · rw [e, P.tangent, mul_zero, mul_zero, zero_smul, zero_smul]
  · rw [scale_old P d h, other_weight P d h e]

/-- The complete d row picks up ε. No division has occurred yet. -/
theorem row_eval (hj : P.j ≠ d) (ε : ℂ) (v : P.J → S) (q : P.J) :
    MvPolynomial.aeval (rescale P d ε v) (moving P d ε q) =
      (if q = Sum.inr d then ε else 1) •
        MvPolynomial.aeval v (P.equations (weights P d ε) q) := by
  rw [P.polynomial_eval]
  by_cases h : q = Sum.inr d
  · rw [ite_eq_left h, h, marked_eval, scale_x, scale_y]
    change _ = ε • (P.atCoords (P.x v) (L d) * P.invs v d - 1)
    rw [smul_sub, Algebra.mul_smul_comm ε, Algebra.smul_def ε (1 : S), mul_one]
  rw [ite_eq_right h, one_smul, common_eval P d ε _ h]
  rcases q with k | i
  · exact tangent_eval P d hj ε v k
  · have hi : i ≠ d := fun e => h (congrArg Sum.inr e)
    change P.atCoords (P.x (rescale P d ε v)) (L i) * P.invs (rescale P d ε v) i - 1 =
      P.atCoords (P.x v) (L i) * P.invs v i - 1
    rw [scale_x, scale_old P d hi]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
