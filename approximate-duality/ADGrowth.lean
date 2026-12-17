module

public import ApproximateDuality

/-! Coset masses and nonnegativity of the two terms in the mixing cost. -/

public section
noncomputable section

namespace ApproximateDuality

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Each coset has probability at most one. -/
theorem cosetMass_le_one (p : Law G) (B : AddSubgroup G) (x : G) :
    cosetMass p B x ≤ 1 := by
  rw [← p.total]
  unfold cosetMass
  exact Finset.sum_le_sum fun y _ => by split <;> simp [p.nonneg]

/-- Each coset has nonnegative probability. -/
theorem cosetMass_nonneg (p : Law G) (B : AddSubgroup G) (x : G) :
    0 ≤ cosetMass p B x := by
  unfold cosetMass
  exact Finset.sum_nonneg fun y _ => by split <;> simp [p.nonneg]

/-- The collision entropy after projection cannot be negative. -/
theorem collision_nonneg (p : Law G) (B : AddSubgroup G) : 0 ≤ collision p B := by
  have lo : 0 ≤ ∑ x, p.mass x * cosetMass p B x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (cosetMass_nonneg p B x)
  have hi : (∑ x, p.mass x * cosetMass p B x) ≤ 1 := by
    rw [← p.total]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (p.nonneg x) (cosetMass_le_one p B x)
  unfold collision bits
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos lo hi)
    (Real.log_nonneg (by norm_num)))

/-- The order of a subgroup is positive, so its base-two logarithm is nonnegative. -/
theorem logSize_nonneg (B : AddSubgroup G) : 0 ≤ logSize B := by
  unfold logSize bits
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply Real.log_nonneg
  exact_mod_cast (Nat.card_pos (α := B))

end ApproximateDuality
