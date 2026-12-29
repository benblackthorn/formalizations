module

public import RFT41OrdinaryQuadrants

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {s : Set E} {f g : E →ₗ[ℝ] ℝ}

/-- The function takes the same value at every pair of points in the set. -/
abbrev fixed (s : Set E) (f : E →ₗ[ℝ] ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, f x = f y

theorem fixed_smaller (hf : fixed s f) (t : Set E) : fixed (s ∩ t) f :=
  fun x hx y hy => hf x hx.1 y hy.1

theorem fixed_counts (hf : fixed s f) : counts (-1) s f := by
  unfold counts hit
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx⟩ := hn
    rw [ite_eq_left (show s.Nonempty from ⟨x, hx⟩)]
    have lo : (s ∩ low f).Nonempty ↔ f x < 0 :=
      ⟨fun ⟨y, hy, h⟩ => (hf y hy x hx) ▸ (show f y < 0 from h), fun h => ⟨x, hx, h⟩⟩
    have hi : (s ∩ high f).Nonempty ↔ 0 < f x :=
      ⟨fun ⟨y, hy, h⟩ => (hf y hy x hx) ▸ (show 0 < f y from h), fun h => ⟨x, hx, h⟩⟩
    have eq : (s ∩ mid f).Nonempty ↔ f x = 0 :=
      ⟨fun ⟨y, hy, h⟩ => (hf x hx y hy).trans h, fun h => ⟨x, hx, h⟩⟩
    simp only [lo, hi, eq]
    rcases lt_trichotomy (f x) 0 with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · simp [h]
    · simp [h, not_lt.mpr h.le, h.ne']
  · have he (a : Set E) : ¬(s ∩ a).Nonempty :=
      fun h => hn ⟨h.choose, h.choose_spec.1⟩
    rw [ite_eq_right (he (low f)), ite_eq_right (he (high f)), ite_eq_right hn,
      ite_eq_right (he (mid f)), mul_zero]

theorem parallel (hf : fixed s f) (hg : fixed s g) :
    quad hit s f g = hit s - hit (s ∩ mid f ∩ mid g) :=
  by_sign (by decide : (-1 : ℤ) * (-1) = 1) (fixed_counts hg)
    (fixed_counts (fixed_smaller hg _)) (fixed_counts (fixed_smaller hg _))
    (fixed_counts (fixed_smaller hf _))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
