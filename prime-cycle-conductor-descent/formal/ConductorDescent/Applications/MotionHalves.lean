module

public import ConductorDescent.Applications.IntegerMotion
import ConductorDescent.Applications.ShortAngles

/-!
# An odd site in an active family

If both height words are even, divide them both by two and
take a square root of the parameter. The same anchor works,
the reduction modulo five stays nonzero and the bound decreases.
-/

public section

namespace ConductorDescent.Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {q M : ℕ}

private def half (U : Heights) : Heights := fun i => U i / 2

private theorem divide (A : CyclicTime 29 → ℂ) (he : ∀ i, Even (U i)) {z w : ℂ}
    (hw : w ^ 2 = z) : vary A U w = vary A (half U) z := by
  funext i
  rw [vary, vary, half, ← hw, ← zpow_natCast, ← zpow_mul,
    show ((2 : ℕ) : ℤ) = 2 by rfl, Int.two_mul_ediv_two_of_even (he i)]

private theorem half_active (hu : Active U) (he : ∀ i, Even (U i)) :
    Active (half U) := by
  obtain ⟨i, hi⟩ := hu
  refine ⟨i, fun h => hi ?_⟩
  rw [← Int.two_mul_ediv_two_of_even (he i)]
  exact dvd_mul_of_dvd_right h 2

private theorem half_limit (h : ∀ i, |U i| ≤ (M + 1 : ℕ)) (he : ∀ i, Even (U i)) :
    ∀ i, |half U i| ≤ M := by
  intro i
  have ht := Int.two_mul_ediv_two_of_even (he i)
  have hl := abs_le.mp (h i)
  unfold half
  rw [abs_le]
  omega

private theorem half_family (hf : Family A B U V q)
    (hu : ∀ i, Even (U i)) (hv : ∀ i, Even (V i)) :
    Family A B (half U) (half V) q := by
  refine ⟨hf.first, hf.second, fun z hz => ?_⟩
  have hw : turn (z.arg / 2) ^ 2 = z := by
    rw [turn_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), turn_arg hz]
  rw [← divide A hu hw, ← divide B hv hw]
  exact hf.circles _ (norm_turn _)

theorem Mobile.odd (h : Mobile q M) :
    ∃ A B U V, Family A B U V q ∧ Limited U V M ∧ Active U ∧ Active V ∧
      ∃ i, Odd (U i) ∨ Odd (V i) := by
  induction M with
  | zero =>
    obtain ⟨_, _, U, _, _, hl, ⟨i, hi⟩, _⟩ := h
    have he : U i = 0 := by simpa using hl.1 i
    exact (hi (he ▸ dvd_zero _)).elim
  | succ M ih =>
    obtain ⟨A, B, U, V, hf, hl, hu, hv⟩ := h
    by_cases ho : ∃ i, Odd (U i) ∨ Odd (V i)
    · exact ⟨A, B, U, V, hf, hl, hu, hv, ho⟩
    have ha : ∀ i, Even (U i) :=
      fun i => Int.not_odd_iff_even.mp fun h => ho ⟨i, Or.inl h⟩
    have hb : ∀ i, Even (V i) :=
      fun i => Int.not_odd_iff_even.mp fun h => ho ⟨i, Or.inr h⟩
    obtain ⟨C, D, X, Y, hg, hm, hx, hy, ho⟩ :=
      ih ⟨_, _, _, _, half_family hf ha hb, ⟨half_limit hl.1 ha, half_limit hl.2 hb⟩,
        half_active hu ha, half_active hv hb⟩
    have he : (M : ℤ) ≤ (↑(M + 1) : ℤ) := by omega
    exact ⟨C, D, X, Y, hg, ⟨fun i => (hm.1 i).trans he, fun i => (hm.2 i).trans he⟩,
      hx, hy, ho⟩

end ConductorDescent.Motion
