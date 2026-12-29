module

public import RFFibreReadback

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)

/-- Specialization of the comparison of points to the complex numbers. -/
noncomputable abbrev pointsAt : P.Zeros η ≃ solutions (chartSystem A η) :=
  compareAt A P η ht hr ℂ

theorem points_read (p : P.Zeros η) :
    (pointsAt A P η ht hr p).val = chart A η (P.representative p.val) :=
  compare_lift A P η ht hr p

theorem chart_iff (v : Idx A → ℂ) : v ∈ solutions (chartSystem A η) ↔ chartZero A η v := by
  change (∀ i, MvPolynomial.aeval (R := ℂ) v (chartSystem A η i) = 0) ↔ _
  simp only [moving_eval, chartZero]

include ht hr in
theorem chart_of_original (p : P.Zeros η) :
    chartZero A η (chart A η (P.representative p.val)) := by
  rw [← points_read A P η ht hr p, ← chart_iff]
  exact Subtype.property _

include ht hr in
theorem original_of_chart (v : Idx A → ℂ) (hv : chartZero A η v) :
    ∃! p : P.Zeros η, chart A η (P.representative p.val) = v := by
  let e := pointsAt A P η ht hr
  let q : solutions (chartSystem A η) := ⟨v, (chart_iff A η v).mpr hv⟩
  refine ⟨e.symm q, ?_, fun p hp => ?_⟩
  · dsimp only
    rw [← points_read A P η ht hr]
    exact congrArg Subtype.val (e.apply_symm_apply q)
  · apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext ((points_read A P η ht hr p).trans hp)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
