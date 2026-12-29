module

public import RFCompactRepresentative
public import Mathlib.LinearAlgebra.Dimension.Free

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open Module Filter Topology Escape LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E) {w : I → ℂ}

/-- Pairs of zero-sum weights and their critical points. -/
abbrev eligible : Set ((I → ℂ) × E) :=
  {p | (∑ i, p.1 i) = 0 ∧ critical L p.1 p.2}

variable {L} {R : Finset I} (A : Entry L w R)

/-- Chart labels using a basis of the tangential space. -/
abbrev Idx := Index I (Fin (finrank ℂ A.P.T))

/-- A chosen finite basis of the tangential space. -/
noncomputable abbrev basisAt := finBasis ℂ A.P.T

/-- Distinguished point of the boundary chart. -/
noncomputable abbrev centre : Idx A → ℂ := marked A.P

/-- Coordinates obtained by lifting a critical point into the boundary chart. -/
noncomputable abbrev chart (η : I → ℂ) (z : E) : Idx A → ℂ :=
  liftRows A.P (basisAt A) η z

/-- All moving chart equations vanish on the assigned coordinates. -/
abbrev chartZero (η : I → ℂ) (x : Idx A → ℂ) : Prop :=
  ∀ i, movingRows A.P (basisAt A) η x i = 0

/-- The asserted property holds for eligible chart zeros near the marked boundary point. -/
abbrev BoundaryCover (P : (I → ℂ) → E → Prop) : Prop :=
  ∃ U : Set (Idx A → ℂ), U ∈ 𝓝 (centre A) ∧
    ∀ η z, (η, z) ∈ eligible L → (∑ i ∈ R, η i) ≠ 0 →
      chart A η z ∈ U → chartZero A η (chart A η z) → P η z

theorem in_boundary {u : E} (hu : u ≠ 0) (hr : Incident L u R)
    {P : (I → ℂ) → E → Prop} (h : BoundaryCover A P) :
    ∀ᶠ p in 𝓝[eligible L] (w, u), P p.1 p.2 := by
  have he : ∀ᶠ p in 𝓝[eligible L] (w, u), p ∈ eligible L := self_mem_nhdsWithin
  have hv : Approach L w u (𝓝[eligible L] (w, u)) Prod.fst Prod.snd :=
    of_norm L (continuous_fst.continuousWithinAt.tendsto)
      (continuous_snd.continuousWithinAt.tendsto) (he.mono fun _ h' => h'.2)
  obtain ⟨U, hU, hu'⟩ := h
  have hc := entry_capture L A (basisAt A) hv hu hr (he.mono fun _ h' => h'.1) U hU
  exact (he.and hc).mono fun p hp =>
    hu' p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
