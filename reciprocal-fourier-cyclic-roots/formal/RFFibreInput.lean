module

import RFT41LogPresentation
public import RFFibreAlgebra

public section

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)

omit [DecidableEq I] in
theorem original_representative (p : P.Zeros η) (g : Dual ℂ E) :
    (P.ordinary η ht ℂ (ordinaryPoint P η ℂ (scalar (P.equations η) p))).z g =
      g (P.representative p.val) := by
  rw [P.ordinary_z, P.rep_apply]; rfl

theorem original_unique (p q : Original A.P η ℂ) (hz : p.z = q.z) : p = q := by
  refine original_ext _ _ _ hz ?_
  funext i
  have h := p.reciprocal i
  rw [hz] at h
  exact same_inverse h (q.reciprocal i)

/-- In the original chart the gauge actually applied to z is α(z),
not a scalar chosen merely from a matching cardinality. -/
theorem chart_input (p : P.Zeros η) (hg : A.P.α (P.representative p.val) ≠ 0)
    (ho : A.D.Ordinary (P.representative p.val))
    (hc : A.D.omega η (P.representative p.val) = 0) :
    originalData A η ℂ ((exterior A).rebase
      (P.ordinary η ht ℂ (ordinaryPoint P η ℂ (scalar (P.equations η) p)))) =
      chartInput A.P η (P.representative p.val) hg ho hc := by
  apply original_unique
  apply LinearMap.ext
  intro g
  rw [data_z, Gauge.complex, original_representative, original_representative, input_z]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
