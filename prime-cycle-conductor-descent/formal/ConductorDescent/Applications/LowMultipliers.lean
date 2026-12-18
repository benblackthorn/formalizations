module

public import ConductorDescent.Applications.LowSkew

/-!
# Uniqueness of both multipliers

A strict minimum of the zero-bin signature determines the time
multiplier. If there is repetition only the identity is used.
The same principle applies to the first nonzero skew of the
digit bins.
-/

public section

namespace ConductorDescent.Nineteen.Low

variable {u v : Word} {a a' : ZMod 19} {b b' : ZMod 5}

private theorem time_conflict (ha : a ∈ times) (hd : a' ∈ times)
    (he : ∀ t ∈ times, score u (a*t) = score v (a'*t))
    (hf : Free u) (hr : Repeated v) : False := by
  have hn := time_ne a ha
  have ht := time_inverse a ha
  have h₇ : (7 : ZMod 19) ∈ times := by decide +kernel
  have h₇' : (7 : ZMod 19) ≠ 1 := by decide
  have hu := he _ ht
  have hv := he _ (time_mul _ h₇ _ ht)
  have hh := hr _ (time_mul _ hd _ ht)
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [mul_inv_cancel₀ hn] at hu
  rw [mul_left_comm a 7, mul_inv_cancel₀ hn, mul_one, mul_left_comm a' 7] at hv
  exact (hf 7 h₇ h₇').ne (hu.trans (hh.trans hv.symm))

theorem time_unique (ha : a ∈ times) (hd : a' ∈ times)
    (he : ∀ t ∈ times, score u (a*t) = score v (a'*t))
    (hu : Free u ∨ (Repeated u ∧ a = 1)) (hv : Free v ∨ (Repeated v ∧ a' = 1)) :
    a = a' := by
  rcases hu with hu | ⟨hu, h₁⟩ <;> rcases hv with hv | ⟨hv, h₂⟩
  · by_contra hn
    have hh := he _ (time_inverse a ha)
    have hs := he _ (time_inverse a' hd)
    have ha' := time_ne _ ha
    have hd' := time_ne _ hd
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    have hx := hu _ (time_mul _ ha _ (time_inverse a' hd)) (by
      intro h
      exact hn (mul_right_cancel₀ (inv_ne_zero hd') (h.trans (mul_inv_cancel₀ hd').symm)))
    have hy := hv _ (time_mul _ hd _ (time_inverse a ha)) (by
      intro h
      exact Ne.symm hn (mul_right_cancel₀ (inv_ne_zero ha') (h.trans (mul_inv_cancel₀ ha').symm)))
    rw [mul_inv_cancel₀ ha'] at hh
    rw [mul_inv_cancel₀ hd'] at hs
    omega
  · exact (time_conflict ha hd he hu hv).elim
  · exact (time_conflict hd ha (fun t ht => (he t ht).symm) hv hu).elim
  exact h₁.trans h₂.symm

theorem letter_unique (hb : b ≠ 0) (hd : b' ≠ 0)
    (he : ∀ i : ℕ, i < 9 → ∀ d, skew u (↑i+1) (b⁻¹*d) = skew v (↑i+1) (b'⁻¹*d))
    (hu : Prompt u ∨ (Silent u ∧ b = 1)) (hv : Prompt v ∨ (Silent v ∧ b' = 1)) :
    b = b' := by
  rcases hu with hu | ⟨hu, h₁⟩ <;> rcases hv with hv | ⟨hv, h₂⟩
  · obtain ⟨i, hi, hf, hu⟩ := hu
    obtain ⟨j, hj, hg, hv⟩ := hv
    rcases lt_trichotomy i j with hn | rfl | hn
    · have hh := he i hi 1
      rw [hf, hv i hn] at hh
      exact ((by decide : (1 : ZMod 5) ≠ 0) ((digit_zero hb 1).mp hh)).elim
    · have hh := he i hi 1
      rw [hf, hg, mul_one, mul_one] at hh
      exact (by decide +kernel : ∀ x y : ZMod 5, x⁻¹ = y⁻¹ → x = y) b b' hh
    have hh := he j hj 1
    rw [hu j hn, hg] at hh
    exact ((by decide : (1 : ZMod 5) ≠ 0) ((digit_zero hd 1).mp hh.symm)).elim
  · exact (prompt_ne hb he hu hv).elim
  · exact (prompt_ne hd (fun i hi d => (he i hi d).symm) hv hu).elim
  exact h₁.trans h₂.symm

end ConductorDescent.Nineteen.Low
