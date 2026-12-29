module

public import RFT41OrdinarySplit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Sum over four open half-spaces minus the sum over their four pairwise sectors. -/
noncomputable abbrev quad (v : Set E → ℤ) (s : Set E) (f g : E →ₗ[ℝ] ℝ) : ℤ :=
  (v (s ∩ low f) + v (s ∩ high f)) + (v (s ∩ low g) + v (s ∩ high g)) -
    ((v (s ∩ low f ∩ low g) + v (s ∩ low f ∩ high g)) +
     (v (s ∩ high f ∩ low g) + v (s ∩ high f ∩ high g)))

/-- Counting identity for the negative, positive and zero slices. -/
abbrev counts (σ : ℤ) (s : Set E) (f : E →ₗ[ℝ] ℝ) : Prop :=
  hit (s ∩ low f) + hit (s ∩ high f) = hit s + σ * hit (s ∩ mid f)

variable {s : Set E} {f g : E →ₗ[ℝ] ℝ} {σ : ℤ}

/-- The two real cuts have the same sign: both transverse or both
constant. Their product, not either sign separately, enters the loss. -/
theorem by_sign (hσ : σ * σ = 1) (a : counts σ s g)
    (b : counts σ (s ∩ low f) g) (c : counts σ (s ∩ high f) g)
    (d : counts σ (s ∩ mid g) f) :
    quad hit s f g = hit s - hit (s ∩ mid f ∩ mid g) := by
  unfold counts at a b c d
  rw [Set.inter_right_comm s (mid g) (low f),
    Set.inter_right_comm s (mid g) (high f),
    Set.inter_right_comm s (mid g) (mid f)] at d
  rw [quad, b, c, a]
  calc
    _ = hit s + σ * hit (s ∩ mid g) -
        σ * (hit (s ∩ low f ∩ mid g) + hit (s ∩ high f ∩ mid g)) := by ring
    _ = hit s - σ * σ * hit (s ∩ mid f ∩ mid g) := by rw [d]; ring
    _ = _ := by rw [hσ, one_mul]

theorem flex_value {v : E} (h : f v = 0) (p : ℝ → Prop) :
    flexible {x | p (f x)} v := by
  intro x hx
  exact Filter.Eventually.of_forall fun t => by
    change p (f (x + t • v))
    rw [map_add, map_smul, h, smul_zero, add_zero]
    exact hx

theorem across (hs : Convex ℝ s) {v w : E} (hv : flexible s v) (hw : flexible s w)
    (a : f v = 1) (b : g v = 0) (c : f w = 0) (d : g w = 1) :
    quad hit s f g = hit s - hit (s ∩ mid f ∩ mid g) := by
  apply by_sign (σ := 1) (one_mul _)
  · simpa only [counts, one_mul] using split_hit hs hw d
  · simpa only [counts, one_mul] using split_hit (hs.inter (low_convex f))
      (flex_inter hw (flex_value c (fun t => t < 0))) d
  · simpa only [counts, one_mul] using split_hit (hs.inter (high_convex f))
      (flex_inter hw (flex_value c (fun t => 0 < t))) d
  · simpa only [counts, one_mul] using split_hit (hs.inter (mid_convex g))
      (flex_inter hv (flex_value b (fun t => t = 0))) a

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
