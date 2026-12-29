module

public import RFCompactUniform

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open Module Filter Topology Escape LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E) {w : I → ℂ}

/-- The uniform result on the original homogeneous representatives,
for any scalar-invariant covering test. -/
theorem uniform_projective [Nonempty I] (P : (I → ℂ) → E → Prop)
    (hs : ∀ η z (c : ℂ), c ≠ 0 → P η (c • z) → P η z)
    (H : Hypotheses L w) (a : Plan L w)
    (ho : ∀ u ∈ unitCritical L w, ∀ᶠ z in 𝓝 u, ∀ η, P η z)
    (hb : ∀ R ha, BoundaryCover (a R ha) P) :
    ∀ᶠ η in 𝓝 w, ∀ z, (η, z) ∈ eligible L → P η z := by
  refine (uniform_sphere L P H a ho hb).mono ?_
  intro η h z hz
  obtain ⟨c, hc, hr, hcz⟩ := unit_representative L hz.2
  exact hs η z c hc (h _ hr ⟨hz.1, hcz⟩)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
