module

public import WalshRank

import WSolution

/-! # Concrete applications of the verified leaf results -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

open Gates

/-- Equality of the two input bits is a single leaf. -/
theorem equality_applied : Leaf 1 (fun x y : Word 1 => phase (x 0 = y 0)) :=
  WalshRank.Verified.equality 1 (ZMod 2) (fun x => x 0) (fun y => y 0)

/-- The rectangle where both input bits are one is a single leaf. -/
theorem rectangle_applied : Leaf 1 (fun x y : Word 1 => phase (x 0 = 1 ∧ y 0 = 1)) :=
  WalshRank.Verified.rectangle 1 (fun x => x 0 = 1) (fun y => y 0 = 1)

/-- The unequal bit pairs form a coset of the diagonal and give a single leaf. -/
theorem affine_applied :
    let H := LinearMap.ker (LinearMap.fst (ZMod 2) (Word 1) (Word 1) -
      LinearMap.snd (ZMod 2) (Word 1) (Word 1))
    let p : Word 1 × Word 1 := (fun _ => 1, 0)
    Leaf 1 (fun x y => phase ((x, y) - p ∈ H)) := by
  intro H p
  exact WalshRank.Verified.affine 1 H p

/-- Comparing the two bits as real scores takes at most two tests. -/
theorem order_applied :
    Leaf 2 (fun x y : Word 1 => phase (((x 0).val : ℝ) ≥ ((y 0).val : ℝ))) :=
  WalshRank.Verified.order 1 (fun x => (x 0).val) (fun y => (y 0).val)

/-- Checking for a one on the left and a zero on the right uses a depth-one AND. -/
theorem conjunction_applied :
    let children (i : Fin 2) : Table 1 :=
      if i = 0 then fun x _ => phase (x 0 = 1) else fun _ y => phase (y 0 = 0)
    Computes 2 1 1 (fun x y => phase (∀ i, children i x y = -1)) := by
  intro children
  have hchildren (i : Fin 2) : Computes 2 1 0 (children i) := by
    apply Computes.input
    by_cases hi : i = 0
    · simpa [children, hi] using WalshRank.Verified.rectangle 1 (fun x => x 0 = 1) (fun _ => True)
    · simpa [children, hi] using WalshRank.Verified.rectangle 1 (fun _ => True) (fun y => y 0 = 0)
  exact WalshRank.Verified.conjunction 1 2 1 0 2 children le_rfl hchildren

/-- Hashing one-bit equality gives rank at most 128 and pointwise error at most 1/32. -/
theorem hash_applied :
    PRank (fun x y : Word 1 => phase (x 0 = y 0)) (2 ^ 7) ((2 : ℝ) ^ (5 : ℕ))⁻¹ :=
  WalshRank.Verified.hash 1 1 0 1 (fun x y => phase (x 0 = y 0)) le_rfl (by decide)
    equality_applied

end WalshRank.Examples
