module

public import ApproximateDuality

/-! Changing fixed signs does not change the collision entropy of an independent sum. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical
variable {G : Type} [Fintype G] {t : ℕ}

/-- Expanding the square gives two draws in the same fibre. -/
theorem collision_fibres {I : Type} [Fintype I] (w : I → ℝ) (f : I → G) :
    (∑ z, (∑ x, if f x = z then w x else 0) ^ 2) =
      ∑ xy : I × I, if f xy.1 = f xy.2 then w xy.1 * w xy.2 else 0 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [ite_mul, mul_ite, eq_comm (a := f y)]

/-- Swap the two inputs at the negative positions. The swap is its own inverse. -/
private def swapSigns (neg : Fin t → Bool) :
    Equiv.Perm ((Fin t → G) × (Fin t → G)) where
  toFun xy := (fun i => if neg i then xy.2 i else xy.1 i,
               fun i => if neg i then xy.1 i else xy.2 i)
  invFun xy := (fun i => if neg i then xy.2 i else xy.1 i,
                fun i => if neg i then xy.1 i else xy.2 i)
  left_inv xy := by ext i <;> by_cases hi : neg i <;> simp [hi]
  right_inv xy := by ext i <;> by_cases hi : neg i <;> simp [hi]

/-- Even for distinct input laws, the two collision probabilities agree exactly. -/
theorem signed_collision [AddCommGroup G] (p : Fin t → Law G) (neg : Fin t → Bool) :
    (∑ z, (∑ x : Fin t → G, if (∑ i, if neg i then -x i else x i) = z
      then ∏ i, (p i).mass (x i) else 0) ^ 2) = ∑ z, sumMass p z ^ 2 := by
  let w (x : Fin t → G) := ∏ i, (p i).mass (x i)
  let f (x : Fin t → G) := ∑ i, if neg i then -x i else x i
  let g (x : Fin t → G) := ∑ i, x i
  unfold sumMass
  rw [collision_fibres w f, collision_fibres w g]
  apply Fintype.sum_equiv (swapSigns neg)
  intro xy
  let uv := swapSigns neg xy
  have hd : f xy.1 - f xy.2 = g uv.1 - g uv.2 := by
    unfold f g
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : neg i <;> simp [uv, swapSigns, hi, sub_eq_add_neg, add_comm]
  have hw : w xy.1 * w xy.2 = w uv.1 * w uv.2 := by
    unfold w
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : neg i <;> simp [uv, swapSigns, hi, mul_comm]
  have heq : f xy.1 = f xy.2 ↔ g uv.1 = g uv.2 := by rw [← sub_eq_zero, hd, sub_eq_zero]
  rw [if_congr heq hw rfl]

end ApproximateDuality
