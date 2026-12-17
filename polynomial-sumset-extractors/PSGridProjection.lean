module

public import PSGridSampleData

/-! A common linear projection with regular fibers on two sets. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n : ℕ} {G : Type} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

private def deviation (A : Finset (V n)) (π : V n →ₗ[F] G) (z : G) : ℝ :=
  (Fintype.card G : ℝ) * (A.filter fun x => π x = z).card - A.card

private theorem sum_sq_deviation (A : Finset (V n)) (π : V n →ₗ[F] G) :
    ∑ z, (deviation A π z) ^ 2 =
      (Fintype.card G : ℝ) * ∑ y ∈ A, deviation A π (π y) := by
  have mass : (∑ z, ((A.filter fun x => π x = z).card : ℝ)) = A.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := π)
      (fun _ _ => Finset.mem_univ _)).symm
  have centered : ∑ z, deviation A π z = 0 := by
    unfold deviation
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mass, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_self]
  calc
    _ = ∑ z, ((Fintype.card G : ℝ) * (∑ x ∈ A with π x = z, deviation A π z) -
        A.card * deviation A π z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← sub_mul, sq]
      rfl
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, centered, mul_zero,
        sub_zero, Finset.sum_fiberwise']

private def normalizedError (A : Finset (V n)) (π : V n →ₗ[F] G) : ℝ :=
  (∑ z, (deviation A π z) ^ 2) / A.card

section

variable [Fintype (V n →ₗ[F] G)]

/-- Evaluation at a nonzero difference is onto, so its kernel contains a fraction
`1 / |G|` of the linear maps. -/
private theorem collision_count {x y : V n} (hne : x ≠ y) :
    (Finset.univ.filter fun π : V n →ₗ[F] G => π x = π y).card * Fintype.card G =
      Fintype.card (V n →ₗ[F] G) := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
  have hbit : x p - y p = 1 := (show ∀ a b : F, a ≠ b → a - b = 1 by decide) _ _ hp
  let D : (V n →ₗ[F] G) →ₗ[F] G := LinearMap.applyₗ (x - y)
  have onto : Function.Surjective D := by
    intro z
    refine ⟨(LinearMap.proj p : V n →ₗ[F] F).smulRight z, ?_⟩
    change (x p - y p) • z = z
    rw [hbit, one_smul]
  have hker := AddSubgroup.card_ker_mul_card_of_surjective (f := D.toAddMonoidHom) onto
  change Nat.card {π : V n →ₗ[F] G // π (x - y) = 0} * Nat.card G =
    Nat.card (V n →ₗ[F] G) at hker
  simpa only [map_sub, sub_eq_zero, Nat.card_eq_fintype_card, Fintype.card_subtype] using hker

private theorem sum_deviation_at (A : Finset (V n)) {y : V n} (hy : y ∈ A) :
    (∑ π : V n →ₗ[F] G, deviation A π (π y)) =
      Fintype.card (V n →ₗ[F] G) * ((Fintype.card G : ℝ) - 1) := by
  let M : ℝ := Fintype.card G
  have expand (π : V n →ₗ[F] G) :
      deviation A π (π y) = ∑ x ∈ A, (M * (if π x = π y then 1 else 0) - 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rfl
  simp_rw [expand]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem y hy]
  · simp [M, mul_sub]
  · intro x _ hne
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_comm, sub_eq_zero]
    unfold M
    exact_mod_cast collision_count (G := G) hne

/-- Dividing the squared error by the size of the source gives the same average
for every nonempty source. -/
private theorem sum_normalizedError (A : Finset (V n)) (hA : 0 < (A.card : ℝ)) :
    (∑ π : V n →ₗ[F] G, normalizedError A π) =
      ∑ _π : V n →ₗ[F] G, (Fintype.card G : ℝ) * (Fintype.card G - 1 : ℝ) := by
  simp only [normalizedError, div_eq_mul_inv, ← Finset.sum_mul, sum_sq_deviation,
    ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun y hy => sum_deviation_at (G := G) A hy),
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm (A.card : ℝ), ← mul_assoc, mul_inv_cancel_right₀ hA.ne']
  ac_rfl

private theorem exists_small_error (A B : Finset (V n))
    (hA : 0 < (A.card : ℝ)) (hB : 0 < (B.card : ℝ)) :
    ∃ π : V n →ₗ[F] G, normalizedError A π ≤ 2 * (Fintype.card G : ℝ) ^ 2 ∧
      normalizedError B π ≤ 2 * (Fintype.card G : ℝ) ^ 2 := by
  have avg : (∑ π : V n →ₗ[F] G, (normalizedError A π + normalizedError B π)) ≤
      ∑ _π : V n →ₗ[F] G, 2 * (Fintype.card G : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, sum_normalizedError A hA, sum_normalizedError B hB,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun _ _ => ?_
    rw [← two_mul, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)) (by norm_num)
  obtain ⟨π, _, hπ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  have nonneg (S : Finset (V n)) : 0 ≤ normalizedError S π :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact ⟨π, (le_add_of_nonneg_right (nonneg B)).trans hπ,
    (le_add_of_nonneg_left (nonneg A)).trans hπ⟩

end

private theorem grid_label_card (i j m : ℕ) :
    (Fintype.card (GridLabel i j m) : ℝ) = 2 ^ ((i + j) * m) := by
  simp only [GridLabel, V, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm (i + j) m,
    Nat.mul_add, pow_add, pow_mul]

private theorem error_budget {h e a : ℕ} (hsize : 2 ^ (2 * h + 2 * e + 12) ≤ a) :
    2 * ((2 : ℝ) ^ h) ^ 2 * (8 * 2 ^ e) ^ 2 ≤ a := by
  calc
    _ = (2 : ℝ) ^ (2 * h + 2 * e + 7) := by ring
    _ ≤ a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (by decide : 7 ≤ 12) _)).trans hsize

private theorem regular_of_small_error {i j m e : ℕ} (A : Finset (V n))
    (π : V n →ₗ[F] GridLabel i j m)
    (hsize : 2 ^ (2 * ((i + j) * m) + 2 * e + 12) ≤ A.card)
    (hA : 0 < (A.card : ℝ))
    (herr : normalizedError A π ≤ 2 * (Fintype.card (GridLabel i j m) : ℝ) ^ 2) :
    GridRegular e A π := by
  intro z
  rw [← grid_label_card]
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ ∑ w, (deviation A π w) ^ 2 :=
      Finset.single_le_sum (f := fun w => (deviation A π w) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
    _ ≤ 2 * (Fintype.card (GridLabel i j m) : ℝ) ^ 2 * A.card :=
      (div_le_iff₀ hA).mp herr
    _ ≤ _ := by
      rw [grid_label_card, div_pow, le_div_iff₀ (by positivity), mul_right_comm, sq (A.card : ℝ)]
      exact mul_le_mul_of_nonneg_right (error_budget hsize) hA.le

/-- One linear map gives the required relative error in every fiber on both sets. -/
theorem grid_projection : GridProjection := by
  intro n i j m e A B hA hB
  let : Fintype (V n →ₗ[F] GridLabel i j m) :=
    Fintype.ofInjective _ LinearMap.coe_injective
  have posA : 0 < (A.card : ℝ) := by exact_mod_cast (Nat.pow_pos (by decide)).trans_le hA
  have posB : 0 < (B.card : ℝ) := by exact_mod_cast (Nat.pow_pos (by decide)).trans_le hB
  obtain ⟨π, errA, errB⟩ := exists_small_error (G := GridLabel i j m) A B posA posB
  exact ⟨π, regular_of_small_error A π hA posA errA, regular_of_small_error B π hB posB errB⟩

end PolynomialSums
