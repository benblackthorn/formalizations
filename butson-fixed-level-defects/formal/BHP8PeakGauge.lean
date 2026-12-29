module

public import BHP8PeakSectors

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Basic

public section

/- The full moment is divided by 36^r, even with one external clock.
   The order in the gauge is q*6^r, where q=1 denotes the bare product. -/
noncomputable section
namespace BHP8.Peak
open Filter
open scoped Real Topology

/-- Dimension of the row and column phase space at order `q·6^r`. -/
@[expose] def cut (q r : ℕ) : ℕ := 2 * (q * 6^r) - 1

private theorem negligible (q : ℕ) (s : ℕ → ℝ) (hs : ∀ r, 0 ≤ s r)
    (h : Tendsto (fun r => s r * (1/6 : ℝ)^r) atTop (𝓝 0)) :
    Tendsto (fun r => s r * ((cut q r : ℝ) / 36^r)) atTop (𝓝 0) := by
  have u := (tendsto_const_nhds (x := 2 * (q : ℝ))).mul h
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u ?_ ?_
  · intro r
    exact mul_nonneg (hs r) (by positivity)
  · intro r
    have b : (cut q r : ℝ) ≤ 2 * ((q : ℝ) * 6^r) := by
      exact_mod_cast (show cut q r ≤ 2 * (q * 6^r) from Nat.sub_le _ _)
    calc
      _ ≤ s r * ((2 * ((q : ℝ) * 6^r)) / 36^r) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b (by positivity)) (hs r)
      _ = 2 * (q : ℝ) * (s r * (1/6 : ℝ)^r) := by
        rw [show (1/6 : ℝ) = 6/36 by norm_num, div_pow]
        ring

private theorem subtract_cut {q : ℕ} {E Ep : ℕ → ℕ}
    (strip : ∀ r, E r = cut q r + Ep r)
    {s : ℕ → ℝ} {a : ℝ} (hs : ∀ r, 0 ≤ s r)
    (small : Tendsto (fun r => s r * (1/6 : ℝ)^r) atTop (𝓝 0))
    (full : Tendsto (fun r => s r * ((E r : ℝ) / 36^r)) atTop (𝓝 a)) :
    Tendsto (fun r => s r * ((Ep r : ℝ) / 36^r)) atTop (𝓝 a) := by
  have h := full.sub (negligible q s hs small)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro r
  rw [strip r, Nat.cast_add]
  ring

/-- Scaled limits for the real and rational dimensions with common identity-sector weight. -/
@[expose] def Leading (w : ℝ) (E J : ℕ → ℕ) : Prop :=
  Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((E r : ℝ) / 36^r))
    atTop (𝓝 (w * alpha / 4)) ∧
  Tendsto (fun r : ℕ => (r : ℝ)^3 * ((J r : ℝ) / 36^r))
    atTop (𝓝 (w * (27 / π) / 4))

/-- Eventual positivity and the limit of the rational share multiplied by `r^(5/2)`. -/
@[expose] def Share (E J : ℕ → ℕ) : Prop :=
  (∀ᶠ r in atTop, 0 < E r) ∧
  Tendsto (fun r : ℕ => ((r : ℝ)^3 * ((J r : ℝ) / 36^r)) /
      (Real.sqrt (r : ℝ) * ((E r : ℝ) / 36^r)))
    atTop (𝓝 (9 * Real.sqrt (3/π)))

theorem anchored {q : ℕ} {w : ℝ} {E J Ep Jp : ℕ → ℕ}
    (hE : ∀ r, E r = cut q r + Ep r) (hJ : ∀ r, J r = cut q r + Jp r)
    (h : Leading w E J) : Leading w Ep Jp := by
  have e : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (1/6 : ℝ)^n) atTop (𝓝 0) := by
    have g := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (sq_nonneg (1/6 : ℝ))
      (by norm_num)).sqrt
    rw [Real.sqrt_zero] at g
    refine g.congr' (Eventually.of_forall ?_)
    intro n
    rw [pow_one, ← pow_mul, Nat.mul_comm 2 n, pow_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/6) n)]
  exact ⟨subtract_cut hE (s := fun r => Real.sqrt (r : ℝ))
      (fun _ => Real.sqrt_nonneg _) e h.1,
    subtract_cut hJ (s := fun r => (r : ℝ)^3) (fun _ => by positivity)
      (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num) (by norm_num)) h.2⟩

theorem share {w : ℝ} {E J : ℕ → ℕ} (hw : 0 < w) (h : Leading w E J) :
    Share E J := by
  have p := Real.pi_pos
  have hp : 0 < w * alpha / 4 := by unfold alpha; positivity
  have pos := (tendsto_order.mp h.1).1 0 hp
  have live : ∀ᶠ r in atTop, 0 < E r := by
    filter_upwards [pos] with r hr
    by_contra hn
    have h0 : E r = 0 := by omega
    simp [h0] at hr
  have k : (w * (27/π) / 4) / (w * alpha / 4) = 9 * Real.sqrt (3/π) := by
    apply (div_eq_iff hp.ne').mpr
    have a : alpha = Real.sqrt (3/π) :=
      (Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) π).symm
    rw [a]
    calc
      _ = w * 9 * Real.sqrt (3/π)^2 / 4 := by rw [Real.sq_sqrt (by positivity)]; ring
      _ = _ := by ring
  have g := h.2.div h.1 hp.ne'
  rw [k] at g
  exact ⟨live, g⟩

/-- Read the quotient of normalized moments in the unscaled printed convention. -/
theorem share_readback {E J : ℕ → ℕ} (h : Share E J) :
    (∀ᶠ r in atTop, 0 < E r) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^2 * Real.sqrt (r : ℝ) * ((J r : ℝ) / E r))
      atTop (𝓝 (9 * Real.sqrt (3/π))) := by
  refine ⟨h.1, h.2.congr' ?_⟩
  filter_upwards [h.1, eventually_gt_atTop (0 : ℕ)] with r he hr
  have en : (0 : ℝ) < E r := Nat.cast_pos.mpr he
  have rn : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have dn : (0 : ℝ) < 36 ^ r := pow_pos (by norm_num) _
  apply (div_eq_iff (mul_pos (Real.sqrt_pos.2 rn) (div_pos en dn)).ne').mpr
  calc
    _ = (r : ℝ)^2 * Real.sqrt (r : ℝ)^2 * ((J r : ℝ) / 36^r) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg r)]
      ring
    _ = _ := by field_simp [en.ne', dn.ne']

end BHP8.Peak
end
