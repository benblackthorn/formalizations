module

public import RFT41OrdinaryGauge
public import Mathlib.Analysis.Convex.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module Filter Topology
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Open negative half-space of a real linear form. -/
abbrev low (f : E →ₗ[ℝ] ℝ) : Set E := {x | f x < 0}
/-- Open positive half-space of a real linear form. -/
abbrev high (f : E →ₗ[ℝ] ℝ) : Set E := {x | 0 < f x}
/-- Zero set of a real linear form. -/
abbrev mid (f : E →ₗ[ℝ] ℝ) : Set E := {x | f x = 0}

/-- Each point stays inside the set for small displacements in the given direction. -/
abbrev flexible (s : Set E) (v : E) : Prop :=
  ∀ x ∈ s, ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ s

theorem low_convex (f : E →ₗ[ℝ] ℝ) : Convex ℝ (low f) :=
  (convex_Iio (𝕜 := ℝ) (0 : ℝ)).linear_preimage f

theorem high_convex (f : E →ₗ[ℝ] ℝ) : Convex ℝ (high f) :=
  (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage f

theorem mid_convex (f : E →ₗ[ℝ] ℝ) : Convex ℝ (mid f) :=
  (convex_singleton (𝕜 := ℝ) (0 : ℝ)).linear_preimage f

variable {s : Set E} {f : E →ₗ[ℝ] ℝ} {v : E}

theorem sign_both (hv : flexible s v) (hf : f v = 1) (hz : (s ∩ mid f).Nonempty) :
    (s ∩ low f).Nonempty ∧ (s ∩ high f).Nonempty := by
  obtain ⟨x, hx, he⟩ := hz
  change f x = 0 at he
  have ht : {t : ℝ | x + t • v ∈ s} ∈ 𝓝 0 := hv x hx
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ht
  have move (t : ℝ) (hb : |t| < r) : x + t • v ∈ s := by
    apply h
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
  have read (t : ℝ) : f (x + t • v) = t := by
    rw [map_add, map_smul, he, hf, smul_eq_mul, zero_add, mul_one]
  have hp := half_pos hr
  have hb : |r / 2| < r := by rw [abs_of_pos hp]; exact half_lt_self hr
  constructor
  · refine ⟨x + (-(r / 2)) • v, ?_, ?_⟩
    · exact move _ (by rw [abs_neg]; exact hb)
    · change f _ < 0
      rw [read]
      exact neg_lt_zero.mpr hp
  · refine ⟨x + (r / 2) • v, move _ hb, ?_⟩
    change 0 < f _
    rw [read]
    exact hp

theorem sign_zero (hs : Convex ℝ s) (hl : (s ∩ low f).Nonempty)
    (hh : (s ∩ high f).Nonempty) : (s ∩ mid f).Nonempty := by
  obtain ⟨x, hx, h₁⟩ := hl
  obtain ⟨y, hy, h₂⟩ := hh
  have hz : (0 : ℝ) ∈ f '' s :=
    (hs.linear_image f).ordConnected.out (Set.mem_image_of_mem f hx)
      (Set.mem_image_of_mem f hy) ⟨le_of_lt h₁, le_of_lt h₂⟩
  obtain ⟨z, hz, he⟩ := hz
  exact ⟨z, hz, he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
