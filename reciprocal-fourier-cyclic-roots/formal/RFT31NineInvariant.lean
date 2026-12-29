module

public import RFT31NineScore
public import RFT31NineCompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem score_shift (w : Word) (r : Time) {t : Time} (ht : IsUnit t)
    {s : Phase} (hs : IsUnit s) (k : Time) :
    score (fun i => s * w (t * i + r)) k = score w (t * k) := by
  let e : Time ≃ Time :=
    { toFun := fun j => t * j + r
      invFun := fun j => t⁻¹ * (j - r)
      left_inv := fun j => by simp only [add_sub_cancel_right, ← mul_assoc,
        ZMod.inv_mul_of_unit t ht, one_mul]
      right_inv := fun j => by simp only [← mul_assoc, ZMod.mul_inv_of_unit t ht,
        one_mul, sub_add_cancel] }
  exact Fintype.sum_equiv e _ _ fun j => line_shift w t r hs k j

theorem score_neg (w : Word) (k : Time) : score w (-k) = score w k := by
  have comm (a b : ℕ) : a ^ 2 + b ^ 2 = b ^ 2 + a ^ 2 := add_comm _ _
  unfold score
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold localScore
  rw [neg_neg, comm (code w j (-k))]

theorem score_move (g : Move) (hg : Valid g) (x : Pair) (k : Time) (b : Bool) :
    score (act g x b) k = score (x (toggle g.swap b)) (g.time * k) := by
  have ht := orient_unit (g.reverse b) hg.1
  have hs := orient_unit (g.reverse b) hg.2
  refine (score_shift (x (toggle g.swap b)) (g.shift b) ht hs k).trans ?_
  cases h : g.reverse b <;> simp [orient, neg_mul, score_neg]

/-- The two direction signs disappear before taking the product.
Only a common time unit permits this identity. -/
theorem invariant (g : Move) (hg : Valid g) (x : Pair) (k : Time) :
    product (act g x) k = product x (g.time * k) := by
  rw [product, score_move g hg, score_move g hg, product]
  cases h : g.swap <;> simp [toggle, mul_comm]

theorem product_neg (x : Pair) (k : Time) : product x (-k) = product x k := by
  rw [product, score_neg, score_neg, product]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
