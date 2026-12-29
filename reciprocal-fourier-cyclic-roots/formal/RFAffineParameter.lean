module

public import RFAffinePolynomial

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Move all weights together; inverse rows do not move. -/
noncomputable abbrev slope (m : I → ℂ) : P.J → MvPolynomial P.J ℂ :=
  Sum.elim (fun k => form L m (P.invs MvPolynomial.X) (P.b k)) (fun _ => 0)

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem affine_weights (w m : I → ℂ) (ε : ℂ) (h : I → S) (y : E) :
    form L (fun i => w i + ε * m i) h y =
      form L w h y + algebraMap ℂ S ε * form L m h y := by
  simp only [form_apply, Algebra.smul_def, map_add, map_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq I] in
theorem fixed (w m : I → ℂ) (ε : ℂ) :
    fixedRows (P.equations w) (P.slope m) ε = P.equations (fun i => w i + ε * m i) := by
  funext j
  rcases j with k | i
  · exact (affine_weights (L := L) w m ε (P.invs (S := MvPolynomial P.J ℂ) MvPolynomial.X)
      (P.b k : E)).symm
  · simp [fixedRows, equations, slope, system]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
