module

public import RFDeconeMaps

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable (w : I → ℂ) (hw : ∑ i, w i = 0)

theorem original_roundtrip (p : Original P w S) :
    toOriginal P b w hw (toChart P b w hw p) = p := by
  have hs := unscale_anchor P p.z p.h p.reciprocal
  apply original_ext P
  · rw [toOriginal_z, toChart_s, toChart_x]
    exact point_extract P b p.z p.gauge _ hs
  · rw [toOriginal_h, toChart_t, toChart_d]
    exact ambient_chart D _ _ hs _

theorem chart_roundtrip (p : OpenChart P b w S) :
    toChart P b w hw (toOriginal P b w hw p) = p := by
  apply chart_ext P b
  · rw [toChart_s, toOriginal_z, point_anchor]
  · rw [toChart_t, toOriginal_h, unscale_ambient P _ _ (anchor_inverse P b p)]
  · rw [toChart_x, toOriginal_z, toOriginal_h,
      unscale_ambient P _ _ (anchor_inverse P b p), extract_point P b _ _ p.unit]
  · rw [toChart_d, toOriginal_z, toOriginal_h, point_anchor, chart_ambient D _ _ p.unit]

/-- Equivalence of open chart solutions and normalized original solutions. -/
@[expose] noncomputable def ordinaryEquiv (A : Type*) [CommRing A] [Algebra ℂ A] :
    OpenChart P b w A ≃ Original P w A where
  toFun := toOriginal P b w hw
  invFun := toChart P b w hw
  left_inv := chart_roundtrip P b w hw
  right_inv := original_roundtrip P b w hw

theorem ordinaryEquiv_apply (p : OpenChart P b w S) :
    ordinaryEquiv P b w hw S p = toOriginal P b w hw p := rfl

theorem ordinaryEquiv_symm (p : Original P w S) :
    (ordinaryEquiv P b w hw S).symm p = toChart P b w hw p := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
