module

public import RFDeconeEquiv

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable {A : Type*} [CommRing A] [Algebra ℂ A] (f : S →ₐ[ℂ] A) (w : I → ℂ)

theorem map_dlog (C : Circuit I E) (h : I → S) (y : E) :
    f (dlog C w h y) = dlog C w (f ∘ h) y := by
  simp only [dlog_apply, map_sum, map_smul, Function.comp_apply]

/-- Change of scalars for an original normalized solution. -/
@[expose] noncomputable def changeOriginal (p : Original P w S) : Original P w A where
  z := f.toLinearMap.comp p.z
  h := f ∘ p.h
  gauge := (congrArg f p.gauge).trans (map_one f)
  reciprocal i := by
    change f (p.z (D.ell i)) * f (p.h i) = 1
    rw [← map_mul, p.reciprocal, map_one]
  critical := by
    apply LinearMap.ext
    intro y
    rw [← map_dlog f w D p.h y, p.critical, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]

theorem changeOriginal_z (p : Original P w S) (L : Module.Dual ℂ E) :
    (changeOriginal P f w p).z L = f (p.z L) := rfl

theorem changeOriginal_h (p : Original P w S) :
    (changeOriginal P f w p).h = f ∘ p.h := rfl

/-- Change of scalars for an open chart solution. -/
@[expose] noncomputable def changeChart (p : OpenChart P b w S) : OpenChart P b w A where
  s := f p.s
  t := f p.t
  x := f ∘ p.x
  d := f ∘ p.d
  unit := by rw [← map_mul, p.unit, map_one]
  regular i := by
    rw [Function.comp_apply, ← map_pole, ← map_mul, p.regular, map_one]
  first := by rw [← map_radial, p.first, map_zero]
  other k := by rw [← map_angle, p.other, map_zero]

theorem changeChart_s (p : OpenChart P b w S) : (changeChart P b f w p).s = f p.s := rfl

theorem changeChart_t (p : OpenChart P b w S) : (changeChart P b f w p).t = f p.t := rfl

theorem changeChart_x (p : OpenChart P b w S) : (changeChart P b f w p).x = f ∘ p.x := rfl

theorem changeChart_d (p : OpenChart P b w S) : (changeChart P b f w p).d = f ∘ p.d := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
