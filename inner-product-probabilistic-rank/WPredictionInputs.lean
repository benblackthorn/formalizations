module

public import WalshRank

import WSign
import WSolution

/-! # Concrete applications of amplification, Walsh overlap and fixing the coins -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

private theorem coin_nonneg (b : Bool) : 0 ≤ (if b then 1 - 1 / 3 else 1 / 3 : ℝ) := by
  cases b <;> norm_num

private theorem coin_total : (∑ b : Bool, if b then 1 - 1 / 3 else (1 / 3 : ℝ)) = 1 := by
  norm_num [Fintype.sum_bool]

private theorem coin_rank (b : Bool) : (if b then walshMatrix 1 else 0).rank ≤ 2 := by
  simpa using (if b then walshMatrix 1 else 0).rank_le_card_width

private theorem coin_error (x y : Word 1) :
    (∑ b : Bool, if (if b then walshMatrix 1 else 0) x y = (walsh x y : ℂ) then 0
      else if b then 1 - 1 / 3 else (1 / 3 : ℝ)) = 1 / 3 := by
  rcases walsh_sign x y with h | h <;> norm_num [Fintype.sum_bool, walshMatrix, h]

/-- The noisy one-bit Walsh predictor amplifies from error one third to one quarter. -/
theorem amplify_applied : PRank (walsh (n := 1)) (4 ^ 64) (1 / 4) := by
  have hrank : PRank (walsh (n := 1)) 2 (1 / 3) :=
    ⟨Bool, inferInstance, fun b => if b then 1 - 1 / 3 else 1 / 3,
      fun b => if b then walshMatrix 1 else 0, coin_nonneg, coin_total, coin_rank,
      fun x y => (coin_error x y).le⟩
  simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, one_div] using
    WalshRank.Verified.amplify 1 2 2 walsh (by decide) (by decide) walsh_sign hrank

/-- The one-bit Walsh sign table has nonzero lift and the stated cosine and correlation bounds. -/
theorem sign_applied :
    liftTable (walsh (n := 1)) ≠ 0 ∧
      cosSq (liftTable (walsh (n := 1))) = corr (walsh (n := 1)) ^ 2 ∧
      |corr (walsh (n := 1))| ≤ 1 :=
  WalshRank.Verified.sign 1 walsh walsh_sign

/-- The coin that selects the Walsh matrix or zero has an outcome of positive weight
with at most half the entries changed. -/
theorem fix_applied :
    let p : (Bool → ℝ) := fun b => if b then 1 - 1 / 3 else 1 / 3
    let M : (Bool → CM 1) := fun b => if b then walshMatrix 1 else 0
    ∃ b : Bool, 0 < p b ∧ (M b).rank ≤ 2 ∧ Sparse (changes (liftTable walsh) (M b)) 1 1 := by
  simpa only [Nat.cast_one] using
    WalshRank.Verified.fix 1 2 1 walsh Bool (inferInstance : Fintype Bool)
      (fun b => if b then 1 - 1 / 3 else 1 / 3) (fun b => if b then walshMatrix 1 else 0)
      coin_nonneg coin_total coin_rank (fun x y => by
        rw [coin_error x y]
        norm_num)

end WalshRank.Examples
