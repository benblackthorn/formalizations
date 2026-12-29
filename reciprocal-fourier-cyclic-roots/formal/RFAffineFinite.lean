module

import RFCompactFinite
public import RFCompactPolynomial
public import RFAffineContinuity

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L) {w : I → ℂ}

/-- Special finiteness for the actual decone quotient, including any
nonreduced original roots. No unbalanced length input is required. -/
theorem special_finite (H : Hypotheses L w) :
    Module.Finite ℂ (P.Scheme w) ∧ (P.Zeros w).Finite := by
  apply compact_affine
  change IsCompact (P.Zeros w)
  rw [image_unit _ w H.total]
  apply (unitCritical_compact L H).image_of_continuousOn
  exact fun _ h => (P.readings_continuous h.2.1).continuousWithinAt

theorem normalized_unique (H : Hypotheses L w) (p q : P.Zeros w)
    (c : ℂ) (hc : c ≠ 0) (he : c • P.representative p = P.representative q) : p = q := by
  have hp := (P.root_to_original w H.total p.property).2.2
  have hq := (P.root_to_original w H.total q.property).2.2
  apply Subtype.ext
  exact hp.symm.trans (((P.readings_scale _ c hc).symm.trans (congrArg P.readings he)).trans hq)

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
