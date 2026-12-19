module

public import WalshRank

/-! # The binary pairing turns sums of words into products of signs -/

public section
namespace WalshRank

variable {n : ℕ}

theorem walsh_symm (x y : Word n) : walsh x y = walsh y x := by
  simp only [walsh, mul_comm (x _) (y _)]

theorem walsh_add (x y z : Word n) : walsh (x + y) z = walsh x z * walsh y z := by
  let s : ZMod 2 → ℝ := fun a => if a = 0 then 1 else -1
  have h (a b : ZMod 2) : s (a + b) = s a * s b := by
    have hb : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases hb a with rfl | rfl <;> rcases hb b with rfl | rfl <;>
      simp [s, show (1:ZMod 2) + 1 = 0 by decide]
  change s (∑ i, (x+y) i * z i) = s _ * s _
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h]

theorem walsh_add_right (x y z : Word n) : walsh x (y+z) = walsh x y * walsh x z := by
  rw [walsh_symm, walsh_add, walsh_symm y, walsh_symm z]

private theorem walsh_sum {I : Type} (s : Finset I) (a : I → Word n) (y : Word n) :
    walsh (∑ i ∈ s, a i) y = ∏ i ∈ s, walsh (a i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [walsh]
  | @insert i t h ih => rw [Finset.sum_insert h, walsh_add, ih, Finset.prod_insert h]

theorem walsh_grid {p : ℕ} (a b : Fin p → Word n) :
    (∏ i, ∏ j, walsh (a i) (b j)) = walsh (∑ i, a i) (∑ j, b j) := by
  rw [walsh_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [walsh_symm _ (∑ j, b j), walsh_sum]
  exact Finset.prod_congr rfl fun j _ => walsh_symm _ _

end WalshRank
