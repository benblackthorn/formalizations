module

public import WWireInputs

import WGeoFinal
import WMatrixExamples
import WSolution

/-! # Concrete applications of the rectangle cost and angle bounds -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

open Bridge

private def ones : CM 1 := Matrix.of fun _ _ => 1

private def unit : CM 1 := Matrix.of fun x y => if x = 0 ∧ y = 0 then 1 else 0

private theorem ones_rank_le : (ones.rank : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) := by
  rw [show ones.rank = 1 from ones_rank 1, Nat.cast_one, Real.rpow_zero]

private theorem unit_entries_le :
    (entries fun x y => unit x y ≠ 0 : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) := by
  have : Unique {z : Word 1 × Word 1 // unit z.1 z.2 ≠ 0} :=
    { default := ⟨(0, 0), by simp [unit]⟩
      uniq := by
        rintro ⟨⟨x, y⟩, hxy⟩
        have h0 : x = 0 ∧ y = 0 := by
          by_contra h
          exact hxy (by simp [unit, h])
        exact Subtype.ext (Prod.ext h0.1 h0.2) }
  rw [entries, Nat.card_unique, Nat.cast_one, Real.rpow_zero]

/-- The one-bit all-ones matrix satisfies the charged-rectangle cosine bound at width one. -/
theorem angle_applied :
    let X : CM 1 := Matrix.of fun _ _ => 1
    let P : ℝ := (3 + Real.sqrt (1 + (0 : ℝ) ^ 2)) * 1 + (1 - 0) * 0
    cosSq X ≤ (2 : ℝ) ^ ((P - (3 + Real.sqrt (1 + (1 : ℝ) ^ 2)) * 1) / (1 + 1)) := by
  intro X P
  have hcost : Cost (corners 1 (Word 1)) (charged X) P := by
    simpa only [P, Nat.cast_one] using
      WalshRank.Verified.rankcost 1 X 1 0 0 zero_lt_one le_rfl zero_le_one le_rfl ones_rank_le
  simpa only [Nat.cast_one] using
    WalshRank.Verified.angle 1 X 1 P le_rfl (ones_nonzero 1) zero_lt_one hcost

/-- The one-bit all-ones matrix has rank one and meets the rank cost bound
at width one and tolerance one quarter. -/
theorem rankcost_applied :
    let M : CM 1 := Matrix.of fun _ _ => 1
    SupplyAt (corners 1 (Word 1)) (charged M)
      ((3 + Real.sqrt (1 + (0 : ℝ) ^ 2)) * 1 + (1 - 0) * 0) (1 / 4) := by
  intro M
  simpa only [SupplyAt, Nat.cast_one] using
    WalshRank.Verified.rankcost 1 M 1 0 0 zero_lt_one le_rfl zero_le_one le_rfl ones_rank_le
        (1 / 4) (by norm_num)

/-- The one-bit matrix unit at `(0, 0)` has support size one and meets the
sparse cost bound at tolerance one quarter. -/
theorem sparsecost_applied :
    let M : CM 1 := Matrix.of fun x y => if x = 0 ∧ y = 0 then 1 else 0
    SupplyAt (corners 1 (Word 1)) (charged M)
      ((2 + 0 + Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) * 1 + (1 - 0) * 0) (1 / 4) := by
  intro M
  simpa only [SupplyAt, Nat.cast_one] using
    WalshRank.Verified.sparsecost 1 M 1 0 0 zero_lt_one le_rfl zero_le_one le_rfl unit_entries_le
        (1 / 4) (by norm_num)

/-- A one-bit matrix unit also tests the angle bound via the sparse price. -/
theorem sparse_angle_applied :
    let X : CM 1 := Matrix.of fun x y => if x = 0 ∧ y = 0 then 1 else 0
    cosSq X ≤ (2 : ℝ) ^ ((3 - (3 + Real.sqrt (1 + (1 : ℝ) ^ 2))) / (1 + 1)) := by
  intro X
  have hx : X ≠ 0 := by
    intro h
    simpa [X] using congrArg (fun M : CM 1 => M 0 0) h
  have hs : Cost (corners 1 (Word 1)) (charged X) 3 := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
      WalshRank.Verified.sparsecost 1 X 1 0 0 zero_lt_one le_rfl zero_le_one
        le_rfl unit_entries_le
  simpa only [Nat.cast_one, mul_one] using Bridge.charged_test 1 X 1 3 le_rfl hx zero_lt_one hs

end WalshRank.Examples
