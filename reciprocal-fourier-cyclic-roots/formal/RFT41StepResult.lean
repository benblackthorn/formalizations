module

public import RFT41StepFinite
public import RFT41SplitDimensions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Finiteness of the original two cuts precedes and is independent
of the common-ring cancellation and of analytic conservation. -/
theorem cuts_finite (hd : rows L (Finset.univ.erase d) = ⊤) (hj : P.j ≠ d)
    (hn : ∀ i, L i ≠ 0) (h₂ : 1 < finrank ℂ E) :
    Module.Finite ℂ (CoordRing (eraseRows P d)) ∧
      Module.Finite ℂ (CoordRing (sliceRows P d)) := by
  obtain ⟨ho, hs⟩ := both_weights P d hd hj (hn d) h₂
  exact ⟨erasure_finite P d hj hn ho, slice_finite P d hj (hn d) hs⟩

/-- On the same gauge, all three original finite lengths, allowing
shared support and nonreduced points. This is not a rank-sum formula. -/
theorem length_step (hd : rows L (Finset.univ.erase d) = ⊤) (hj : P.j ≠ d)
    (hn : ∀ i, L i ≠ 0) (h₂ : 1 < finrank ℂ E) {w : I → ℂ} (hw : Good L w) :
    Module.Finite ℂ (CoordRing (ProductPencil.centre P d)) ∧
      Module.Finite ℂ (P.Scheme w) ∧
      finrank ℂ (P.Scheme w) = finrank ℂ (CoordRing (eraseRows P d)) +
        finrank ℂ (CoordRing (sliceRows P d)) := by
  obtain ⟨hy, hg⟩ := cuts_finite P d hd hj hn h₂
  obtain ⟨hf, add⟩ := add_cuts P d hy hg
  obtain ⟨hf', eq⟩ := good_length P d hd hj hn hf hw
  exact ⟨hf, hf', eq.trans add⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
