module

public import ADGrowth
import ADMixLower

/-! Preservation of the slope test and its collision entropy consequence. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical
variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- The slope test in Section 3, written using the subgroup index. -/
@[expose] def hasSlope (p : Law G) (a : ℝ) : Prop :=
  ∀ (B : AddSubgroup G) x, cosetMass p B x ≤ (B.index : ℝ) ^ (-a)

/-- The law of an image counts the full mass of each fibre. -/
@[expose] def imageLaw {I J : Type} [Fintype I] [Fintype J] (p : Law I) (f : I → J) : Law J where
  mass y := ∑ x, if f x = y then p.mass x else 0
  nonneg _ := Finset.sum_nonneg fun x _ => by split <;> simp [p.nonneg]
  total := by
    rw [Finset.sum_comm]
    simp [p.total]

/-- A coset in the image pulls back to the corresponding coset of the preimage subgroup. -/
theorem cosetMass_image (p : Law G) (f : G →+ D) (B : AddSubgroup D) (x : G) :
    cosetMass (imageLaw p f) B (f x) = cosetMass p (B.comap f) x := by
  unfold cosetMass
  simp only [← Finset.sum_filter]
  rw [Finset.sum_filter _ p.mass]
  simp only [imageLaw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [AddSubgroup.mem_comap, map_sub]

/-- A surjective homomorphism preserves a lower bound on the slope. -/
theorem slope_image {p : Law G} {a : ℝ} (hp : hasSlope p a)
    (f : G →+ D) (hf : Function.Surjective f) : hasSlope (imageLaw p f) a := by
  intro B y
  obtain ⟨x, rfl⟩ := hf y
  rw [cosetMass_image, ← B.index_comap_of_surjective hf]
  exact hp _ _

/-- A bound on all coset masses gives the same bound on the quotient collision probability. -/
theorem collision_of_atom_bound (p : Law G) (B : AddSubgroup G) (r : ℝ)
    (hr : ∀ x, cosetMass p B x ≤ r) : -bits r ≤ collision p B := by
  have hi : (∑ x, p.mass x * cosetMass p B x) ≤ r := calc
    _ ≤ ∑ x, p.mass x * r :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x) (p.nonneg x)
    _ = _ := by rw [← Finset.sum_mul, p.total, one_mul]
  unfold collision bits
  exact neg_le_neg (div_le_div_of_nonneg_right (Real.log_le_log (collisionMass_pos p B) hi)
    (Real.log_nonneg (by norm_num)))

/-- The number of bits in the quotient is the difference of the two log orders. -/
theorem bits_index (B : AddSubgroup G) :
    bits B.index = bits (Fintype.card G) - logSize B := by
  have hi : 0 < (B.index : ℝ) := by exact_mod_cast (AddSubgroup.index_pos (H := B))
  have hb : 0 < (Nat.card B : ℝ) := by exact_mod_cast (Nat.card_pos (α := B))
  unfold bits logSize
  rw [← Nat.card_eq_fintype_card, ← B.index_mul_card, Nat.cast_mul,
    Real.log_mul hi.ne' hb.ne', add_div, bits, add_sub_cancel_right]

/-- Slope implies the spread hypothesis used in Section 8. -/
theorem slope_entropy {p : Law G} {a : ℝ} (hp : hasSlope p a) (B : AddSubgroup G) :
    a * (bits (Fintype.card G) - logSize B) ≤ collision p B := by
  have hi : 0 < (B.index : ℝ) := by exact_mod_cast (AddSubgroup.index_pos (H := B))
  have h := collision_of_atom_bound p B _ (hp B)
  rw [← bits_index]
  unfold bits at h ⊢
  rwa [Real.log_rpow hi, neg_mul, neg_div, neg_neg, mul_div_assoc] at h

end ApproximateDuality
