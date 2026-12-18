module

public import ConductorDescent.Applications.LowScore

/-!
# Detecting a digit multiplier by the first nonzero skew

Subtract opposite transition bins at a fixed lag. These differences
agree across a coupled pair because the lag of its second row is
reversed. Test the differences at lags one through nine.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- Difference of opposite bins at one lag. -/
@[expose]
def skew (u : Word) (t : ZMod 19) (d : ZMod 5) : ZMod 5 :=
  hist u t d - (hist u t (-d) : ZMod 5)

/-- Vanishing skew at all tested lags. -/
@[expose]
def Silent (u : Word) : Prop := ∀ i : ℕ, i < 9 → ∀ d, skew u (↑i+1) d = 0

/-- The first lag with nonzero skew records the digit itself. -/
@[expose]
def Prompt (u : Word) : Prop := ∃ i : ℕ, i < 9 ∧
  (∀ d, skew u (↑i+1) d = d) ∧ (∀ j < i, ∀ d, skew u (↑j+1) d = 0)

/-- Statistics shared both by equal words and by coupled words. -/
@[expose]
def Agree (u v : Word) : Prop :=
  (∀ a ∈ times, score u a = score v a) ∧ ∀ t, t ≠ 0 → ∀ d, skew u t d = skew v t d

variable {u v : Word}

theorem agree_of_eq (h : u = v) : Agree u v := by
  subst v
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Coupled.agree (h : Coupled u v) : Agree u v := by
  refine ⟨fun a ha => h.score_eq (time_ne a ha), ?_⟩
  intro t ht d
  have h₁ := h t ht d
  have h₂ := h t ht (-d)
  rw [Columns.hist_neg] at h₁ h₂
  simp only [neg_neg, neg_eq_zero] at h₂
  have he := add_right_cancel (h₁.trans h₂.symm)
  rw [skew, skew, sub_eq_sub_iff_add_eq_add, add_comm (hist v t d : ZMod 5)]
  exact he

theorem Agree.letters {a c c' : ZMod 19} {b b' : ZMod 5} {s s' : Bool}
    (h : Agree (place u a b c s) (place v a b' c' s'))
    (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) (i : ℕ) (hi : i < 9) (d : ZMod 5) :
    skew u (↑i+1) (b⁻¹*d) = skew v (↑i+1) (b'⁻¹*d) := by
  have ht : (↑i+1 : ZMod 19) ≠ 0 := by
    intro he
    rw [← Nat.cast_one, ← Nat.cast_add] at he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have he := h.2 _ (div_ne_zero ht ha) d
  simpa only [skew, histogram u ha hb, histogram v ha hb', mul_div_cancel₀ _ ha,
    mul_neg] using he

theorem prompt_ne {b b' : ZMod 5} (hb : b ≠ 0)
    (he : ∀ i : ℕ, i < 9 → ∀ d, skew u (↑i+1) (b⁻¹*d) = skew v (↑i+1) (b'⁻¹*d))
    (hu : Prompt u) (hv : Silent v) : False := by
  obtain ⟨i, hi, hd, _⟩ := hu
  have hh := he i hi 1
  rw [hd, hv i hi] at hh
  exact (by decide : (1 : ZMod 5) ≠ 0) ((digit_zero hb 1).mp hh)

end ConductorDescent.Nineteen.Low
