module

public import RFT41OrdinaryTrack

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Reciprocal of one plus the subdivision index. -/
noncomputable abbrev widthQ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem width_pos (k : ℕ) : 0 < widthQ k := by
  unfold widthQ
  positivity

/-- k+1 steps, including a meaningful k=0. Later indices stay at 1. -/
@[expose] noncomputable def tick (k i : ℕ) (t : unitInterval) : unitInterval :=
  if h : i ≤ k then
    ⟨((i : ℝ) + (t : ℝ)) / ((k : ℝ) + 1), by
      have hi : (i : ℝ) ≤ k := Nat.cast_le.mpr h
      exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (by positivity),
        (div_le_one (by positivity : 0 < (k : ℝ) + 1)).mpr (add_le_add hi t.property.2)⟩⟩
  else 1

theorem tick_cont (k i : ℕ) : Continuous (tick k i) := by
  unfold tick
  by_cases hi : i ≤ k
  · simp only [dite_eq_left hi]
    exact ((continuous_const.add continuous_subtypeVal).div_const _).subtype_mk _
  · simp only [dite_eq_right hi]
    exact continuous_const

theorem tick_first (k : ℕ) : tick k 0 0 = 0 := by
  apply Subtype.ext
  simp [tick]

theorem tick_last (k : ℕ) : tick k (k + 1) 0 = 1 := by
  simp [tick]

theorem tick_step (k i : ℕ) : tick k i 1 = tick k (i + 1) 0 := by
  rcases lt_trichotomy i k with hl | he | hg
  · apply Subtype.ext
    simp [tick, hl.le, Nat.succ_le_of_lt hl]
  · subst k
    apply Subtype.ext
    have hn : (i : ℝ) + 1 ≠ 0 := by positivity
    simp [tick, hn]
  · simp [tick, not_le_of_gt hg, not_le_of_gt (Nat.lt_succ_of_lt hg)]

theorem tick_thin (k i : ℕ) (t u : unitInterval) :
    |(tick k i t : ℝ) - (tick k i u : ℝ)| ≤ widthQ k := by
  by_cases hi : i ≤ k
  · simp only [tick, dite_eq_left hi, ← sub_div, add_sub_add_left_eq_sub, widthQ,
      abs_div, abs_of_pos (show 0 < (k : ℝ) + 1 by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_le.mpr ⟨by linarith [t.property.1, u.property.2],
      by linarith [u.property.1, t.property.2]⟩
  · simp only [tick, dite_eq_right hi, sub_self, abs_zero]
    exact (width_pos k).le

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
