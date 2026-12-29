module

public import RFFibreHomogeneous

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)

include ht hr in
/-- A simple moving point contributes exactly one in the original
ordinary decone, at its unique actual matching representative. -/
theorem simple_image (v : Idx A → ℂ) (hv : chartZero A η v)
    (hf : Module.Finite ℂ (PointFactor (chartSystem A η) v))
    (hone : FreeBasis.pointLength (chartSystem A η) v = 1) :
    ∃ p : P.Zeros η, chart A η (P.representative p.val) = v ∧
      (∀ r : P.Zeros η, chart A η (P.representative r.val) = v → r = p) ∧
      Module.Finite ℂ (PointFactor (P.equations η) p.val) ∧
      FreeBasis.pointLength (P.equations η) p.val = 1 := by
  obtain ⟨p, he, hu⟩ := original_of_chart A P η ht hr v hv
  let q : solutions (chartSystem A η) := ⟨v, (chart_iff A η v).mpr hv⟩
  have hm := literal_match A P η ht hr p q he
  obtain ⟨hfp, hl⟩ := (comparison A P η ht hr).transfer p q hm hf
  exact ⟨p, he, hu, hfp, hl.trans hone⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
