module

public import RFLossTags

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w) (H : Hypotheses L w)

include H in
theorem centre_distinct (s t : Tag P w) (c : ℂ) (hc : c ≠ 0)
    (h : c • centres P a s = centres P a t) : s = t := by
  rcases s with p | r <;> rcases t with q | u
  · exact congrArg Sum.inl (P.normalized_unique H p q c hc h)
  · refine False.elim (boundary_pole a u ?_)
    have hp := (P.root_to_original w H.total p.property).1
    intro i
    change L i (centres P a (.inr u)) ≠ 0
    rw [← h, map_smul, smul_eq_mul]
    exact mul_ne_zero hc (hp i)
  · obtain ⟨i, hi⟩ := r.property.1
    have hq := (P.root_to_original w H.total q.property).1
    refine False.elim (hq i ?_)
    change c • (atFlat a r).P.u = P.representative q.val at h
    rw [← h, map_smul, (boundary_incident a r i).mpr hi, smul_zero]
  · exact congrArg Sum.inr (Subtype.ext (labelled_unique L (atFlat a r) (atFlat a u) c hc h))

include H in
theorem regions : Nonempty (Tubes (centres P a)) := by
  let : Finite (P.Zeros w) := Set.finite_coe_iff.mpr (P.special_finite H).2
  exact separate (centres P a) (centre_ne P a) (centre_distinct P a H)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
