module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # The marginal error in a product of finite laws -/

public section
open Classical

namespace WalshRank

theorem product_rejection {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
    [∀ i, Fintype (Ω i)] (p : ∀ i, Ω i → ℝ) (hp : ∀ i, (∑ a, p i a) = 1)
    (i : ι) (P : Ω i → Prop) :
    (∑ ω : (∀ j, Ω j), if P (ω i) then 0 else ∏ j, p j (ω j)) =
      ∑ a, if P a then 0 else p i a := by
  let q := Function.update p i (fun a => if P a then 0 else p i a)
  calc
    _ = ∑ ω : (∀ j, Ω j), ∏ j, q j (ω j) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : P (ω i)
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_zero (f := fun j => q j (ω j)) (Finset.mem_univ i)
          (by simp [q, h])).symm
      · rw [ite_eq_right h]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst j
          simp [q, h]
        · simp [q, hj]
    _ = ∏ j, ∑ a, q j a := (Fintype.prod_sum q).symm
    _ = ∑ a, q i a := Fintype.prod_eq_single i fun j hj => by simpa [q, hj] using hp j
    _ = _ := by simp [q]

end WalshRank
