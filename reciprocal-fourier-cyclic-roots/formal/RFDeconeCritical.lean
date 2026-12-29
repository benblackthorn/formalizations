module

public import RFDeconeProjective
public import RFDeconeContraction

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

omit [Algebra ℂ S] in
theorem cancel_scale (s t a : S) (hst : s * t = 1) (ha : s * a = 0) : a = 0 := by
  have h := congrArg (fun r => t * r) ha
  change t * (s * a) = t * 0 at h
  rwa [← mul_assoc, mul_comm t s, hst, one_mul, mul_zero] at h

/-- On the ordinary open, the original dlog equations and our chart
equations cut out exactly the same functor, even for nonreduced tests. -/
theorem critical_iff (w : I → ℂ) (hw : ∑ i, w i = 0) (s t : S) (hst : s * t = 1)
    (x : ι → S) (d : I → S) (hp : ∀ i, pole P b s x i * d i = 1) :
    radialRow P b w s x d = 0 ∧ (∀ k, angleRow P b w s d k = 0) ↔
      dlog D w (ambientInv D t d) = 0 := by
  have hr := scale_radial P b w s t hst x d hp
  have ha := scale_angle P b w s t hst d
  constructor
  · rintro ⟨hr₀, ha₀⟩
    have hb (k : ι) : s * dlog D w (ambientInv D t d) (b k) = 0 :=
      (ha k).trans (ha₀ k)
    apply extend_test P b
    · have he := projective_u P b w s t x d hp
      rwa [hr₀, add_zero, hw, map_zero] at he
    · apply cancel_scale s t _ hst
      simpa only [hb, mul_zero, Finset.sum_const_zero, add_zero, hr₀] using hr
    · intro k
      exact cancel_scale s t _ hst (hb k)
  · intro h
    constructor
    · simpa only [h, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using
        hr.symm
    · intro k
      simpa only [h, LinearMap.zero_apply, mul_zero] using (ha k).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
