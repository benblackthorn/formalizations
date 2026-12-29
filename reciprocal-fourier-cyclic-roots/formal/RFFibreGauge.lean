module

public import RFAffineConservation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {α β : Dual ℂ E} {η : I → ℂ} {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Only actual nonzero multiples of original labels are used. -/
structure Gauge (L : I → Dual ℂ E) (α : Dual ℂ E) where
  /-- Label of the form used for the gauge. -/
  index : I
  /-- Scalar relating the gauge to the chosen labelled form. -/
  a : ℂ
  nonzero : a ≠ 0
  equation : α = a • L index

/-- Gauge given directly by the patch form with multiplier one. -/
noncomputable abbrev standard (P : Patch L) : Gauge L (L P.j) :=
  ⟨P.j, 1, one_ne_zero, (one_smul ℂ _).symm⟩

/-- Gauge obtained by normalizing an exterior form at the incident point. -/
noncomputable abbrev exterior {w : I → ℂ} {R : Finset I} (A : Entry L w R) :
    Gauge L A.P.α :=
  ⟨A.j, (A.D.ell A.j A.P.u)⁻¹, inv_ne_zero (A.P.outside _ A.outside), by
    rw [A.gauge, A.labels]⟩

namespace Gauge

variable (b : Gauge L β)

include b in
omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem regular {z : E} (ho : Ordinary L z) : β z ≠ 0 := by
  rw [b.equation, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero b.nonzero (ho _)

/-- Scale required to normalize the point with the new gauge. -/
noncomputable abbrev factor (p : Normal L α η S) : S := b.a⁻¹ • p.h b.index

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem inverse (p : Normal L α η S) : p.z β * b.factor p = 1 := by
  have he : p.z β = b.a • p.z (L b.index) :=
    (congrArg p.z b.equation).trans (map_smul p.z _ _)
  rw [he, factor, Algebra.smul_def, Algebra.smul_def]
  rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ b.nonzero, map_one, one_mul,
    p.reciprocal]

end Gauge

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
