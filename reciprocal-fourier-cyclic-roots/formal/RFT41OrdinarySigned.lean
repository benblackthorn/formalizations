module

public import RFT41OrdinaryValuation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- Euler value on the chosen normalized slice of a set. -/
noncomputable abbrev onGauge (χ : Set E → ℤ) (s : Set E) : ℤ :=
  χ (flat L j ∅ ∩ s)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem gauge_set (J : Finset I) (s : Set E) :
    flat L j ∅ ∩ away L J s = patch L j J s := by
  ext x
  constructor
  · exact fun ⟨⟨hg, _⟩, hs, h⟩ => ⟨hs, hg, h⟩
  · exact fun ⟨hs, hg, h⟩ => ⟨⟨hg, by simp⟩, hs, h⟩

/-- The only input is the open convex normalization and binary valuation
law restricted to this gauge; no characteristic or rank formula is assumed. -/
theorem signed_on_chart (χ : Set E → ℤ) (h : ChartLaw L j (onGauge L j χ)) :
    signedBeta L = (-1 : ℤ) ^ (finrank ℂ E - 1) * χ (chart L j) := by
  have hχ := measure L j h (Finset.univ.erase j) Set.univ isOpen_univ convex_univ
  rw [onGauge, gauge_set, patch_all] at hχ
  rw [signed_from_chart L j, hχ]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
