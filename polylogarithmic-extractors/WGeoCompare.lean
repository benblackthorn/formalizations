module

public import WalshRank

import OAITensorPriceBasic
import OAITensorPriceSums
import WGeoFinal
import WGeoRank
import WGeoSparse

/-! # Choosing a rectangle that balances the rank and support bounds -/

public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

private theorem support_sub_card {n : ℕ} (X B : CM n) :
    Nat.card {z : Word n × Word n // (X - B) z.1 z.2 ≠ 0} = changes X B := by
  simp only [changes, entries, Matrix.sub_apply, sub_ne_zero]

private theorem charged_add_sub {n : ℕ} (X B : CM n) (z : Stage (Word n)) :
    (charged B + charged (X - B)) z = charged X z := by
  have hsum (i j : Word n) : B i j + (X - B) i j = X i j := by
    rw [Matrix.sub_apply, add_comm, sub_add_cancel]
  by_cases hz : z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2
  · simp only [Pi.add_apply, charged, tmul_apply, phase, ite_eq_left hz, ← add_mul, hsum]
  · simp [charged, phase, hz]

/-- The bisector rectangle gives the same scalar gap for both price bounds. -/
private theorem bisector_gaps {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p^2 + q^2 < 1) :
    ∃ s x y : ℝ, 0 < s ∧ x ≤ s ∧ 0 ≤ y ∧ y ≤ 1 ∧
      (Real.sqrt (1 + x^2) + p * (s - x) - Real.sqrt (1 + s^2)) / (1 + s) ≤
        -((1 - Real.sqrt (1 - p ^ 2) * q - p * Real.sqrt (1 - q ^ 2)) / (4 * Real.sqrt 2)) ∧
      (Real.sqrt (y^2 + s^2) + (1 - y) * q - Real.sqrt (1 + s^2)) / (1 + s) ≤
        -((1 - Real.sqrt (1 - p ^ 2) * q - p * Real.sqrt (1 - q ^ 2)) / (4 * Real.sqrt 2)) := by
  let u := Real.sqrt (1 - p^2)
  let v := Real.sqrt (1 - q^2)
  have huArg : 0 < 1 - p^2 := by linarith only [hpq, sq_nonneg q]
  have hvArg : 0 < 1 - q^2 := by linarith only [hpq, sq_nonneg p]
  have hu : 0 < u := Real.sqrt_pos.2 huArg
  have hv : 0 < v := Real.sqrt_pos.2 hvArg
  have huSq : u^2 = 1 - p^2 := Real.sq_sqrt huArg.le
  have hvSq : v^2 = 1 - q^2 := Real.sq_sqrt hvArg.le
  have hU : u^2 + p^2 = 1 := by linarith only [huSq]
  have hV : q^2 + v^2 = 1 := by linarith only [hvSq]
  have hprod : p * q ≤ u * v := by
    apply (sq_le_sq₀ (mul_nonneg hp hq) (mul_nonneg hu.le hv.le)).mp
    calc
      (p * q)^2 ≤ (1 - p^2) * (1 - q^2) := by nlinarith only [hpq]
      _ = (u * v)^2 := by rw [mul_pow, huSq, hvSq]

  -- The denominators are positive since u and v are positive and q is nonnegative.
  let s := (p + v) / (u + q)
  let x := p / u
  let y := s * q / v
  have hsum : 0 < u + q := add_pos_of_pos_of_nonneg hu hq
  have hs : 0 < s := div_pos (add_pos_of_nonneg_of_pos hp hv) hsum
  have hx : 0 ≤ x := div_nonneg hp hu.le
  have hy : 0 ≤ y := div_nonneg (mul_nonneg hs.le hq) hv.le
  have hslope : s * (u + q) = p + v := div_mul_cancel₀ _ hsum.ne'
  have hxu : x * u = p := div_mul_cancel₀ _ hu.ne'
  have hyv : y * v = s * q := div_mul_cancel₀ _ hv.ne'
  have hxs : x ≤ s := by
    apply (mul_le_mul_iff_left₀ hu).mp
    apply (mul_le_mul_iff_left₀ hsum).mp
    calc
      x * u * (u + q) = p * (u + q) := by rw [hxu]
      _ ≤ (p + v) * u := by nlinarith only [hprod]
      _ = s * u * (u + q) := by rw [mul_right_comm s u, hslope]
  have hy1 : y ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hv).mp
    apply (mul_le_mul_iff_left₀ hsum).mp
    calc
      y * v * (u + q) = (p + v) * q := by rw [hyv, mul_right_comm s q, hslope]
      _ ≤ 1 * v * (u + q) := by nlinarith only [hprod]

  -- The two subrectangles are proportional to U and V.
  have hxNorm : Real.sqrt (1 + x^2) = u + p * x := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity)
      (add_nonneg hu.le (mul_nonneg hp hx))).2
    calc
      1 + x^2 = (u^2 + p^2) * (1 + x^2) := by rw [hU, one_mul]
      _ = (u + p * x)^2 + (x * u - p)^2 := by ring
      _ = (u + p * x)^2 := by simp [hxu]
  have hyNorm : Real.sqrt (y^2 + s^2) = q * y + v * s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity)
      (add_nonneg (mul_nonneg hq hy) (mul_nonneg hv.le hs.le))).2
    calc
      y^2 + s^2 = (q^2 + v^2) * (y^2 + s^2) := by rw [hV, one_mul]
      _ = (q * y + v * s)^2 + (y * v - s * q)^2 := by ring
      _ = (q * y + v * s)^2 := by simp [hyv]

  let w := u + p * s
  let d := u * q + p * v
  let t := Real.sqrt (1 + s^2)
  -- The unit lengths and the bisector slope make the two dot products equal.
  have hwV : q + v * s = w := by
    apply mul_right_cancel₀ hsum.ne'
    calc
      (q + v * s) * (u + q) = q * (u + q) + v * (p + v) := by
        rw [add_mul, mul_assoc, hslope]
      _ = u * (u + q) + p * (p + v) := by nlinarith only [hU, hV]
      _ = w * (u + q) := by rw [show w = u + p * s from rfl, add_mul, mul_assoc, hslope]
  have htwice : 2 * w = (u + q) * (1 + s^2) := by
    calc
      2 * w = w + (q + v * s) := by rw [hwV]; ring
      _ = u + q + (s * (u + q)) * s := by rw [hslope]; dsimp [w]; ring
      _ = (u + q) * (1 + s^2) := by ring
  have hsumSq : (u + q)^2 * (1 + s^2) = 2 * (1 + d) := by
    calc
      (u + q)^2 * (1 + s^2) = (u + q)^2 + (s * (u + q))^2 := by ring
      _ = 2 * (1 + d) := by rw [hslope]; dsimp [d]; nlinarith only [hU, hV]
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have htSq : t^2 = 1 + s^2 := Real.sq_sqrt (by positivity)
  have hwSq : 2 * w^2 = t^2 * (1 + d) := by
    calc
      2 * w^2 = (2 * w)^2 / 2 := by ring
      _ = ((u + q)^2 * (1 + s^2)) * (1 + s^2) / 2 := by
        rw [htwice, mul_pow, pow_two (1 + s^2), ← mul_assoc]
      _ = t^2 * (1 + d) := by rw [hsumSq, htSq]; ring

  -- The square of t - w bounds the loss from the bisector dot product.
  have hd : 0 ≤ 1 - d := by
    dsimp [d]
    nlinarith only [hU, hV, sq_nonneg (u - q), sq_nonneg (p - v)]
  have htw : 2 * t * w ≤ t^2 + w^2 := by nlinarith only [sq_nonneg (t - w)]
  have hloss : t * ((1 - d) / 4) ≤ t - w := by
    apply (mul_le_mul_iff_right₀ ht).mp
    calc
      t * (t * ((1 - d) / 4)) = (t^2 - w^2) / 2 := by nlinarith only [hwSq]
      _ ≤ t * (t - w) := by nlinarith only [htw]

  let r := Real.sqrt 2
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hrSq : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hshape : 1 + s ≤ t * r := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg ht.le hr.le)).mp
    rw [mul_pow, htSq, hrSq]
    nlinarith only [sq_nonneg (s - 1)]
  have hscaled : (1 + s) * ((1 - d) / (4 * r)) ≤ t - w := by
    calc
      (1 + s) * ((1 - d) / (4 * r)) = ((1 + s) / r) * ((1 - d) / 4) := by
        field_simp [hr.ne']
      _ ≤ t * ((1 - d) / 4) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).2 hshape) (div_nonneg hd (by norm_num))
      _ ≤ t - w := hloss
  have hgap : (w - t) / (1 + s) ≤ -((1 - d) / (4 * r)) := by
    apply (div_le_iff₀ (show 0 < 1 + s by positivity)).2
    calc
      w - t ≤ -((1 + s) * ((1 - d) / (4 * r))) := by linarith only [hscaled]
      _ = -((1 - d) / (4 * r)) * (1 + s) := by ring

  have hrank : Real.sqrt (1 + x^2) + p * (s - x) = w := by
    rw [hxNorm]
    dsimp [w]
    ring
  have hedit : Real.sqrt (y^2 + s^2) + (1 - y) * q = w := by
    rw [hyNorm, ← hwV]
    ring
  refine ⟨s, x, y, hs, hxs, hy, hy1, ?_, ?_⟩
  · rw [hrank]
    simpa only [d, sub_add_eq_sub_sub] using hgap
  · rw [hedit]
    simpa only [d, sub_add_eq_sub_sub] using hgap

/-- Balance the two price bounds using the angle bisector. -/
theorem comparison : RectComparison := by
  intro n p q X B hn hp hq hpq hX hE hB
  obtain ⟨s, x, y, hs, hxs, hy, hy1, hU, hV⟩ := bisector_gaps hp hq hpq
  let rankPrice := (3 + Real.sqrt (1+x^2)) * (n : ℝ) + (s-x) * (p*n)
  let editPrice := (2 + y + Real.sqrt (s^2+y^2)) * (n : ℝ) + (1-y) * ((1+q)*n)
  let walshPrice := (3 + Real.sqrt (1+s^2)) * (n : ℝ)
  let d := (1 - Real.sqrt (1 - p^2) * q - p * Real.sqrt (1 - q^2)) / (4 * Real.sqrt 2)
  have hnreal : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hwidth : 0 < 1 + s := add_pos zero_lt_one hs
  have hRank : TP (rectangle s (Word n)) (charged B) rankPrice := by
    simpa only [bits_word, rankPrice] using
      tp_rank B s x (p*n) hxs (mul_nonneg hp hnreal) hB
  have hSupport : (Nat.card {z : Word n × Word n // (X - B) z.1 z.2 ≠ 0} : ℝ) ≤
      (2 : ℝ) ^ ((1+q)*n) := by
    rw [support_sub_card]
    exact hE
  have hEdit : TP (rectangle s (Word n)) (charged (X - B)) editPrice := by
    simpa only [bits_word, editPrice] using
      tp_sparse (X - B) s y ((1+q)*n) hy hy1 hSupport
  have hPrice : TP (rectangle s (Word n)) (charged X) (max rankPrice editPrice + (1+s)) :=
    (hRank.add hEdit (width_rectangle s hs (Word n))).congr (charged_add_sub X B)
  have hRankGap : (rankPrice - walshPrice) / (1+s) ≤ (n : ℝ) * -d := by
    calc
      _ = (n : ℝ) *
          ((Real.sqrt (1+x^2) + p * (s-x) - Real.sqrt (1+s^2)) / (1+s)) := by
            dsimp only [rankPrice, walshPrice]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU hnreal
  have hEditGap : (editPrice - walshPrice) / (1+s) ≤ (n : ℝ) * -d := by
    calc
      _ = (n : ℝ) *
          ((Real.sqrt (y^2+s^2) + (1-y) * q - Real.sqrt (1+s^2)) / (1+s)) := by
            dsimp only [editPrice, walshPrice]
            rw [add_comm (s^2) (y^2)]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV hnreal
  have hGap : (max rankPrice editPrice - walshPrice) / (1+s) ≤ (n : ℝ) * -d := by
    rw [← max_sub_sub_right, ← max_div_div_right hwidth.le]
    exact max_le hRankGap hEditGap
  refine (charged_test n X s _ hn hX hs hPrice).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  change (max rankPrice editPrice + (1+s) - walshPrice) / (1+s) ≤ _
  rw [show max rankPrice editPrice + (1+s) - walshPrice =
      (1+s) + (max rankPrice editPrice - walshPrice) by ring,
    add_div, div_self hwidth.ne',
    show 1 - (n : ℝ) * (1 - Real.sqrt (1 - p^2) * q - p * Real.sqrt (1 - q^2)) /
      (4 * Real.sqrt 2) = 1 + (n : ℝ) * -d by dsimp only [d]; ring]
  exact add_le_add_right hGap 1

end WalshRank.Bridge
