module

public import WalshRank
import WGeoCompare

/-! # A strict bound on Walsh overlap from the rank and edit exponents -/

public section
noncomputable section
open Classical

namespace WalshRank

/-- The rank and edit exponents give the strict Walsh overlap bound. -/
theorem Bridge.overlap : OverlapBound := by
  intro n A X B hA hAn hX hSparse hRank
  have hn : 0 < (n : ℝ) := hA.trans_le hAn
  have hnNat : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hn)
  let a : ℝ := A / n
  let p : ℝ := Real.sqrt (a / 8)
  let q : ℝ := 1 - a
  have ha : 0 < a := div_pos hA hn
  have haOne : a ≤ 1 := (div_le_iff₀ hn).2 (by simpa using hAn)
  have han : a * (n : ℝ) = A := div_mul_cancel₀ _ hn.ne'
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hpSq : p ^ 2 = a / 8 := Real.sq_sqrt (by positivity)
  have hq : 0 ≤ q := sub_nonneg.mpr haOne
  have hCircle : p ^ 2 + q ^ 2 < 1 := by
    have haSq := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr haOne)
    dsimp [q]
    nlinarith only [hpSq, ha, haSq]

  have hRankExponent : p * (n : ℝ) = cutoff n A := by
    have hSquare : (p * (n : ℝ)) ^ 2 = A * n / 8 := calc
      _ = (a * (n : ℝ)) * n / 8 := by
        rw [mul_pow, hpSq]
        ring
      _ = _ := by rw [han]
    unfold cutoff
    rw [← hSquare, Real.sqrt_sq (mul_nonneg hp hn.le)]
  have hEditExponent : (1 + q) * (n : ℝ) = 2 * n - A := by
    calc
      _ = 2 * (n : ℝ) - a * n := by
        dsimp [q]
        ring
      _ = _ := by rw [han]
  have hEdits : (changes X B : ℝ) ≤ (2 : ℝ) ^ ((1 + q) * n) := by
    rw [hEditExponent, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    unfold Sparse at hSparse
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n), Nat.cast_mul, Nat.cast_ofNat] at hSparse
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) A)).2 hSparse

  have hDotTerm : p * Real.sqrt (1 - q ^ 2) = a / 2 * Real.sqrt (1 - a / 2) := by
    have hRadicand : a / 8 * (1 - q ^ 2) = (a / 2) ^ 2 * (1 - a / 2) := by
      dsimp [q]
      ring
    change Real.sqrt (a / 8) * Real.sqrt (1 - q ^ 2) = _
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a / 8), hRadicand,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ a / 2)]
  have sqrt_le_linear (t : ℝ) (ht : 0 ≤ t) : Real.sqrt t ≤ (1 + t) / 2 := by
    nlinarith only [Real.sq_sqrt ht, sq_nonneg (Real.sqrt t - 1)]
  have hRankRoot : Real.sqrt (1 - a / 8) ≤ 1 - a / 16 := by
    linarith only [sqrt_le_linear (1 - a / 8) (by linarith only [haOne])]
  have hEditRoot : Real.sqrt (1 - a / 2) ≤ 1 - a / 4 := by
    linarith only [sqrt_le_linear (1 - a / 2) (by linarith only [haOne])]
  have hDot : Real.sqrt (1 - p ^ 2) * q + p * Real.sqrt (1 - q ^ 2) ≤
      1 - 9 * a / 16 - a ^ 2 / 16 := by
    rw [hpSq, hDotTerm]
    calc
      _ ≤ (1 - a / 16) * q + (a / 2) * (1 - a / 4) :=
        add_le_add (mul_le_mul_of_nonneg_right hRankRoot hq)
          (mul_le_mul_of_nonneg_left hEditRoot (by positivity))
      _ = _ := by
        dsimp [q]
        ring

  have hGap : 9 * A / 16 ≤ (n : ℝ) *
      (1 - Real.sqrt (1 - p ^ 2) * q - p * Real.sqrt (1 - q ^ 2)) := by
    calc
      9 * A / 16 = (n : ℝ) * (9 * a / 16) := by
        rw [← han]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hDot, sq_nonneg a]) hn.le
  have hRootTwo : Real.sqrt 2 < (3 : ℝ) / 2 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hScaled : 3 * A / 32 * (4 * Real.sqrt 2) < 9 * A / 16 := by
    calc
      _ = (3 * A / 8) * Real.sqrt 2 := by ring
      _ < (3 * A / 8) * (3 / 2) := mul_lt_mul_of_pos_left hRootTwo (by positivity)
      _ = _ := by ring
  have hExponent : 1 - (n : ℝ) *
      (1 - Real.sqrt (1 - p ^ 2) * q - p * Real.sqrt (1 - q ^ 2)) / (4 * Real.sqrt 2) <
      1 - 3 * A / 32 := by
    have hDenom : 0 < 4 * Real.sqrt (2 : ℝ) := by positivity
    have hRatio := (lt_div_iff₀ hDenom).2 (hScaled.trans_le hGap)
    linarith only [hRatio]
  exact (Bridge.comparison n p q X B hnNat hp hq hCircle hX hEdits
    (by simpa only [hRankExponent] using hRank)).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hExponent)

end WalshRank
