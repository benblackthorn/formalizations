module

public import ConductorDescent.Applications.LeastDrop

/-!
# Only integral multiples of the original direction remain

A compatible recoding is rationally proportional to the
original heights. Subtracting the integral part of the ratio
would give smaller absolute heights if a remainder survived.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

/-- Every integral map on displacements that preserves the two rows'
differences agrees on all occupied heights with one integral scaling. -/
@[expose]
def OneDirection (U V : Heights) : Prop :=
  ∀ g : ℤ → ℤ, g 0 = 0 → Compatible g U → Compatible g V →
    ∃ d : ℤ, (∀ i, g (U i) = d * U i) ∧ ∀ i, g (V i) = d * V i

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {r : ℕ}

private theorem smaller {a b w z : ℤ} (ha : a ≠ 0) (hr : 0 < r)
    (hw : |w| ≤ (r : ℤ)) (he : a * z = b % a * w) : |z| ≤ ((r - 1 : ℕ) : ℤ) := by
  have hz := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_nonneg (Int.emod_nonneg _ ha)] at hz
  have ht : |z| < (r : ℤ) := by
    rw [← mul_lt_mul_iff_right₀ (abs_pos.mpr ha), hz]
    exact (mul_le_mul_of_nonneg_left hw (Int.emod_nonneg _ ha)).trans_lt
      (mul_lt_mul_of_pos_right (Int.emod_lt_abs _ ha) (by omega))
  omega

theorem Least.direction (h : Least U V r) (hf : Frame A B U V 5) : OneDirection U V := by
  intro g hg hu hv
  obtain ⟨a, b, ha, h₁, h₂⟩ := h.proportional hf hg hu hv
  let f : ℤ → ℤ := fun x => 1 * g x - b / a * x
  have he : f 0 = 0 := by simp [f, hg]
  have hl (x : ℤ) (hx : a * g x = b * x) : a * f x = b % a * x := by
    dsimp only [f]
    rw [one_mul, mul_sub, hx, ← mul_assoc, Int.emod_def, sub_mul]
  have hx (i) := hl _ (h₁ i)
  have hy (i) := hl _ (h₂ i)
  have hz : b % a = 0 := by
    by_contra hne
    have hp : 0 < mass (f ∘ U) (f ∘ V) := by
      apply positive.mpr
      rcases positive.mp h.moving with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine .inl ⟨i, fun hi' => ?_⟩
        exact (mul_ne_zero hne hi) ((hx i).symm.trans (mul_eq_zero_of_right _ hi'))
      refine .inr ⟨i, fun hi' => ?_⟩
      exact (mul_ne_zero hne hi) ((hy i).symm.trans (mul_eq_zero_of_right _ hi'))
    have hm (X : Heights) (i) (hi : X i = 0) : (f ∘ X) i = 0 := by
      rw [Function.comp_apply, hi, he]
    have hg := Refinement.change_heights hf he (linear hu _ _) (linear hv _ _)
    have hb := h.lower (s := r - 1) hg hp (mass_le (hm U) (hm V))
      ⟨fun i => smaller ha h.radius (h.limited.1 i) (hx i),
        fun i => smaller ha h.radius (h.limited.2 i) (hy i)⟩
    have := h.radius
    omega
  have hm := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)
  refine ⟨b / a, fun i => mul_left_cancel₀ ha ?_, fun i => mul_left_cancel₀ ha ?_⟩
  · rw [h₁, ← mul_assoc, hm]
  rw [h₂, ← mul_assoc, hm]

end ConductorDescent.MinimalMotion
