module

public import RFDeconePoles

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The original weighted dlog form evaluated with the actual
reciprocals hᵢ of the labelled forms. Test all ambient directions. -/
noncomputable abbrev dlog (C : Circuit I E) (w : I → ℂ) (h : I → S) : E →ₗ[ℂ] S :=
  ∑ i, (C.ell i).smulRight (w i • h i)

theorem dlog_apply (C : Circuit I E) (w : I → ℂ) (h : I → S) (y : E) :
    dlog C w h y = ∑ i, (w i * C.ell i y) • h i := by
  rw [dlog, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change C.ell i y • (w i • h i) = _
  rw [← mul_smul, mul_comm]

/-- Weighted sum of inverse entries times form values on a test vector. -/
noncomputable abbrev sumAt (w : I → ℂ) (d : I → S) (L : I → Module.Dual ℂ E)
    (J : Finset I) (y : E) : S :=
  ∑ i ∈ J, (w i * L i y) • d i

theorem scale_dlog (C : Circuit I E) (w : I → ℂ) (s t : S) (hst : s * t = 1)
    (d : I → S) (y : E) :
    s * dlog C w (ambientInv C t d) y =
      sumAt w d C.row C.R y + s * sumAt w d C.ell C.Rᶜ y := by
  rw [dlog_apply, ← Finset.sum_add_sum_compl C.R, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [times_smul, scale_ambient C s t hst d i hi, ← mul_smul]
    change (w i * C.ell i y * factor C i) • d i =
      (w i * (factor C i * C.ell i y)) • d i
    rw [mul_assoc, mul_comm (C.ell i y)]
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ambientInv, ite_eq_right (Finset.mem_compl.mp hi)]

omit [Fintype ι] in
theorem scale_angle (w : I → ℂ) (s t : S) (hst : s * t = 1) (d : I → S) (k : ι) :
    s * dlog D w (ambientInv D t d) (b k) = angleRow P b w s d k :=
  scale_dlog D w s t hst d (b k)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
