module

public import RFDeconeObjects

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable (w : I → ℂ) (hw : ∑ i, w i = 0)

/-- Convert an open chart solution to an original normalized solution. -/
@[expose] noncomputable def toOriginal (p : OpenChart P b w S) : Original P w S where
  z := point P b p.s p.x
  h := ambientInv D p.t p.d
  gauge := point_gauge P b _ _
  reciprocal i := (pole_product P b p.s p.t p.unit p.x p.d i).trans (p.regular i)
  critical := (critical_iff P b w hw p.s p.t p.unit p.x p.d p.regular).mp
    ⟨p.first, p.other⟩

theorem toOriginal_z (p : OpenChart P b w S) :
    (toOriginal P b w hw p).z = point P b p.s p.x := rfl

theorem toOriginal_h (p : OpenChart P b w S) :
    (toOriginal P b w hw p).h = ambientInv D p.t p.d := rfl

/-- Construct the open chart solution from a normalized original solution. -/
@[expose] noncomputable def toChart (p : Original P w S) : OpenChart P b w S := by
  let s := p.z (D.row P.a)
  let t := unscale P p.h
  let x := extractCoords P b p.z t
  let d := chartInv D s p.h
  have hst : s * t = 1 := unscale_anchor P p.z p.h p.reciprocal
  have hz : point P b s x = p.z := point_extract P b p.z p.gauge t hst
  have hd : ambientInv D t d = p.h := ambient_chart D s t hst p.h
  have hp (i : I) : pole P b s x i * d i = 1 := by
    rw [← pole_product P b s t hst x d i, hz, hd]
    exact p.reciprocal i
  have h := (critical_iff P b w hw s t hst x d hp).mpr (hd.symm ▸ p.critical)
  exact ⟨s, t, x, d, hst, hp, h.1, h.2⟩

theorem toChart_s (p : Original P w S) :
    (toChart P b w hw p).s = p.z (D.row P.a) := rfl

theorem toChart_t (p : Original P w S) :
    (toChart P b w hw p).t = unscale P p.h := rfl

theorem toChart_x (p : Original P w S) :
    (toChart P b w hw p).x = extractCoords P b p.z (unscale P p.h) := rfl

theorem toChart_d (p : Original P w S) :
    (toChart P b w hw p).d = chartInv D (p.z (D.row P.a)) p.h := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
