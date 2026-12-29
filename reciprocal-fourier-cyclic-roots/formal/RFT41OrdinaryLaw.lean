module

public import RFT41OrdinaryBounded
public import RFT41OrdinarySigned

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem singular_law (m : OpenMV (flat L j ∅)) :
    ChartLaw L j (onGauge L j singular) := by
  have hc := flat_convex L j ∅
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [onGauge, Set.inter_empty]
    exact (empty_chi (∅ : Set E)).2
  · intro s t hs ht
    exact (on_piece_union m hs ht (piece_tame m hc hs) (piece_tame m hc ht)
      (piece_tame m hc (hs.meet ht))).2
  · intro s _ hs
    exact (convex_chi _ (hc.inter hs)).2

theorem chart_tame (m : OpenMV (flat L j ∅)) : Tame (chart L j) := by
  have h := piece_tame m (flat_convex L j ∅)
    (away_piece L (Finset.univ.erase j) (.basic isOpen_univ convex_univ))
  rwa [gauge_set, patch_all] at h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
