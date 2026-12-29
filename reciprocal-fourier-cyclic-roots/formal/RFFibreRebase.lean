module

public import RFFibreGauge

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {α β : Dual ℂ E} {η : I → ℂ} {S : Type*} [CommRing S] [Algebra ℂ S]

namespace Gauge

variable (a : Gauge L α) (b : Gauge L β)

/-- Rescale the point and its reciprocal coordinates to the new gauge. -/
noncomputable abbrev rebase (p : Normal L α η S) : Normal L β η S where
  z := b.factor p • p.z
  h := p.z β • p.h
  gauge := by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, b.inverse]
  reciprocal i := by
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm,
      mul_comm (b.factor p) (p.z β), b.inverse, p.reciprocal, one_mul]
  critical := by rw [form_scale, p.critical, smul_zero]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem rebase_z (p : Normal L α η S) (f : Dual ℂ E) :
    (b.rebase p).z f = b.factor p * p.z f := rfl

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem undo (p : Normal L α η S) : a.rebase (b.rebase p) = p := by
  have hi := a.inverse (b.rebase p)
  rw [b.rebase_z, p.gauge, mul_one, mul_comm] at hi
  apply normal_unique
  apply LinearMap.ext
  intro f
  rw [a.rebase_z, b.rebase_z, ← mul_assoc, hi, one_mul]

/-- Bijection between solutions in two different gauges. -/
noncomputable abbrev between (w : I → ℂ) (A : Type*) [CommRing A] [Algebra ℂ A] :
    Normal L α w A ≃ Normal L β w A where
  toFun := b.rebase
  invFun := a.rebase
  left_inv := a.undo b
  right_inv := b.undo a

end Gauge

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
