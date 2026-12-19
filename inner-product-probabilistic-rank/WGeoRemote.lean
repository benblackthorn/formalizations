module

public import WGeoLayout

import WGeoLines
import WGeoRays
import WGeoRouting

/-! # The cost of extending the grid to fixed endpoints on distant rays -/

open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace

namespace WalshRank.Bridge.Grid

private theorem scaled_norm_le (u : Plane) (a : ℝ) {r n : ℕ} [NeZero r]
    (hn : n ≤ r) : ‖(a * (n : ℝ) / (r : ℝ)) • u‖ ≤ |a| * ‖u‖ := by
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hratio : (n : ℝ) / r ≤ 1 := (div_le_one hr).2 (by exact_mod_cast hn)
  rw [mul_div_assoc, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ (n : ℝ) / r by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg a) hratio)
    (norm_nonneg u)

private theorem hub_norm_le (p q : Plane) {r i j : ℕ} [NeZero r]
    (hi : i ≤ r) (hj : j ≤ r) : ‖hub p q r i j‖ ≤ 2 * ‖p‖ + 2 * ‖q‖ := by
  unfold hub
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using scaled_norm_le p (-2) hi
  · simpa using scaled_norm_le q (-2) hj

private theorem shrink_norm_le (r : ℕ) [NeZero r] (u : Plane) : ‖shrink r u‖ ≤ ‖u‖ := by
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hinv : (r : ℝ)⁻¹ ≤ 1 := by rw [← one_div]; exact (div_le_one hr).2 hrOne
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  exact mul_le_of_le_one_left (norm_nonneg u) hinv

private theorem end_gap (r : ℕ) [NeZero r] (u z : Plane) :
    (z + shrink r u) -
      (((-2 * ((last r).val : ℝ) / (r : ℝ)) • u + z) - shrink r u) = (2 : ℝ) • u := by
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hlast : (last r).val + 1 = r := by
    change r - 1 + 1 = r
    exact Nat.sub_add_cancel (NeZero.pos r)
  have hcast : ((last r).val : ℝ) + 1 = r := by exact_mod_cast hlast
  have hcoeff : (r : ℝ)⁻¹ - (-2 * ((last r).val : ℝ) / r - (r : ℝ)⁻¹) = 2 := by
    rw [show ((last r).val : ℝ) = (r : ℝ) - 1 by linarith only [hcast]]
    field_simp [hr.ne']
    ring
  calc
    _ = ((r : ℝ)⁻¹ - (-2 * ((last r).val : ℝ) / r - (r : ℝ)⁻¹)) • u := by
      rw [shrink, sub_smul, sub_smul]
      abel
    _ = _ := by rw [hcoeff]

private theorem ray_pair_le {u x y : Plane} {R B δ a : ℝ}
    (hu : u ≠ 0) (hR : 0 ≤ R)
    (hray : ∀ x y : Plane, ‖x‖ ≤ B → ‖y‖ ≤ B →
      dist (R • u) x + dist (-(R • u)) y ≤
        2 * R * ‖u‖ - ⟪u, x - y⟫_ℝ / ‖u‖ + δ)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hgap : x - y = a • u) :
    dist (R • u) x + dist (-(R • u)) y ≤ 2 * ‖R • u‖ - a * ‖u‖ + δ := by
  have hnorm : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu).ne'
  have hpair := hray x y hx hy
  rw [hgap, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc a,
    mul_div_cancel_right₀ _ hnorm] at hpair
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, ← mul_assoc]
  exact hpair

public section

theorem remote (p q d : Plane) (hp : p ≠ 0) (hq : q ≠ 0) (hd : d ≠ 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ P Q D : Plane, ∀ r : ℕ, ∀ [NeZero r],
      endsCost p q P Q r + 4 * ropeCost p q d D r ≤
        r * (bulk P Q D - wt p q d + ε) := by
  let B : ℝ := 10 * (1 + ‖p‖ + ‖q‖ + ‖d‖)
  let δ : ℝ := ε / 10
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Rp, hRp, hpRay⟩ := exists_dist_add_neg_le p hp B δ hB hδ
  obtain ⟨Rq, hRq, hqRay⟩ := exists_dist_add_neg_le q hq B δ hB hδ
  obtain ⟨Rd, hRd, hdRay⟩ := exists_dist_add_neg_le d hd B δ hB hδ
  let P : Plane := Rp • p
  let Q : Plane := Rq • q
  let D : Plane := Rd • d
  refine ⟨P, Q, D, ?_⟩
  intro r inst
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hsite {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) {u : Plane}
      (hu : ‖u‖ ≤ ‖p‖ + ‖q‖) : ‖hub p q r i j + u‖ ≤ B := by
    have hnorm := (norm_add_le (hub p q r i j) u).trans
      (add_le_add (hub_norm_le p q hi hj) hu)
    dsimp [B]
    linarith only [hnorm, norm_nonneg p, norm_nonneg q, norm_nonneg d]
  have hpNear : ‖shrink r p‖ ≤ ‖p‖ + ‖q‖ := by
    linarith only [shrink_norm_le r p, norm_nonneg q]
  have hqNear : ‖shrink r q‖ ≤ ‖p‖ + ‖q‖ := by
    linarith only [shrink_norm_le r q, norm_nonneg p]
  have hend : endsCost p q P Q r ≤
      (r : ℝ) * ((2 * ‖P‖ - 2 * ‖p‖ + δ) + (2 * ‖Q‖ - 2 * ‖q‖ + δ)) := by
    unfold endsCost
    calc
      _ ≤ ∑ _i : Fin r, ((2 * ‖P‖ - 2 * ‖p‖ + δ) + (2 * ‖Q‖ - 2 * ‖q‖ + δ)) := by
        refine Finset.sum_le_sum fun i _hi => ?_
        have hx : ‖xp p q i‖ ≤ B := hsite (Nat.zero_le r) i.isLt.le hpNear
        have hy : ‖yp p q i‖ ≤ B := hsite i.isLt.le (Nat.zero_le r) hqNear
        have hxm : ‖xm p q i‖ ≤ B := by
          simpa only [xm, loc, sub_eq_add_neg] using
            hsite (last r).isLt.le i.isLt.le (by simpa only [norm_neg] using hpNear)
        have hym : ‖ym p q i‖ ≤ B := by
          simpa only [ym, loc, sub_eq_add_neg] using
            hsite i.isLt.le (last r).isLt.le (by simpa only [norm_neg] using hqNear)
        have hxGap : xp p q i - xm p q i = (2 : ℝ) • p := by
          simpa only [xp, xm, loc, hub, Nat.cast_zero, mul_zero, zero_div, zero_smul, zero_add]
            using end_gap r p ((-2 * (i.val : ℝ) / r) • q)
        have hyGap : yp p q i - ym p q i = (2 : ℝ) • q := by
          simpa only [yp, ym, loc, hub, Nat.cast_zero, mul_zero, zero_div, zero_smul, add_zero,
            add_comm ((-2 * ((last r).val : ℝ) / r) • q)]
            using end_gap r q ((-2 * (i.val : ℝ) / r) • p)
        exact add_le_add (ray_pair_le hp (zero_lt_one.trans hRp).le hpRay hx hxm hxGap)
          (ray_pair_le hq (zero_lt_one.trans hRq).le hqRay hy hym hyGap)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrope : ropeCost p q d D r ≤
      (2 * (r : ℝ)) * (2 * ‖D‖ + δ) - 2 * (r : ℝ) * ‖d‖ := by
    unfold ropeCost
    calc
      _ ≤ ∑ l : Line r, ((2 * ‖D‖ + δ) - (2 / (r : ℝ) * ‖d‖) * (spanLen l : ℝ)) := by
        refine Finset.sum_le_sum fun l _hl => ?_
        have hshift : shift l ≤ r := by
          have hindex := l.2.isLt
          unfold shift
          split <;> omega
        let z : Plane :=
          if l.1 then hub p q r (shift l) 0 else hub p q r 0 (shift l)
        have hz : ‖z‖ ≤ 2 * ‖p‖ + 2 * ‖q‖ := by
          dsimp [z]
          split
          · exact hub_norm_le p q hshift (Nat.zero_le r)
          · exact hub_norm_le p q (Nat.zero_le r) hshift
        have hplus : ‖dp p q d l‖ ≤ 2 * ‖p‖ + 2 * ‖q‖ + ‖d‖ :=
          (norm_add_le z (shrink r d)).trans (add_le_add hz (shrink_norm_le r d))
        have hspan : ‖(2 * (spanLen l : ℝ) / (r : ℝ)) • d‖ ≤ 2 * ‖d‖ := by
          have hlen : spanLen l ≤ r := Nat.sub_le r (shift l)
          simpa using scaled_norm_le d 2 hlen
        have hdp : ‖dp p q d l‖ ≤ B := by
          dsimp [B]
          linarith only [hplus, norm_nonneg p, norm_nonneg q, norm_nonneg d]
        have hdm : ‖dm p q d l‖ ≤ B := by
          rw [dm]
          refine (norm_sub_le _ _).trans ?_
          dsimp [B]
          linarith only [hplus, hspan, norm_nonneg p, norm_nonneg q, norm_nonneg d]
        have hgap : dp p q d l - dm p q d l = (2 * (spanLen l : ℝ) / (r : ℝ)) • d := by
          rw [dm, sub_sub_cancel]
        calc
          _ ≤ 2 * ‖D‖ - (2 * (spanLen l : ℝ) / (r : ℝ)) * ‖d‖ + δ :=
            ray_pair_le hd (zero_lt_one.trans hRd).le hdRay hdp hdm hgap
          _ = _ := by ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, span_total]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hr.ne']
  calc
    _ ≤ (r : ℝ) * ((2 * ‖P‖ - 2 * ‖p‖ + δ) + (2 * ‖Q‖ - 2 * ‖q‖ + δ)) +
        4 * ((2 * (r : ℝ)) * (2 * ‖D‖ + δ) - 2 * (r : ℝ) * ‖d‖) :=
      add_le_add hend (mul_le_mul_of_nonneg_left hrope (by norm_num))
    _ = _ := by simp only [bulk, wt, δ]; ring

end

end WalshRank.Bridge.Grid
