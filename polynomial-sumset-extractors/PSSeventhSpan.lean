module

public import PSSeventhData
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.FieldTheory.Finiteness
import PSFourier

/-! Counting inputs in an affine subspace by summing over its annihilator. -/

public section
open Classical Module
namespace PolynomialSums.Seventh

variable {m n l : ℕ}

private theorem bitSign_sub (u v : F) : bitSign (u - v) = bitSign u * bitSign v := by
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, bitSign_add]

/-- Outside the subspace, translation by a separating form reverses all signs. -/
private theorem annihilator_sum (U : Submodule F (V m)) [Fintype U.dualAnnihilator] (v : V m) :
    (∑ a : U.dualAnnihilator, bitSign (a.val v)) =
      if v ∈ U then (Fintype.card U.dualAnnihilator : ℝ) else 0 := by
  split
  · rename_i hv
    have zero (a : U.dualAnnihilator) : a.val v = 0 :=
      (Submodule.mem_dualAnnihilator _).mp a.property v hv
    simp [zero, bitSign]
  · rename_i hv
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hv
    push Not at hv
    obtain ⟨f, hf, hfv⟩ := hv
    let b : U.dualAnnihilator := ⟨f, hf⟩
    have hb : bitSign (b.val v) = -1 := ite_eq_right hfv
    have flip := Equiv.sum_comp (Equiv.subRight b) (fun a => bitSign (a.val v))
    simp only [Equiv.subRight_apply, Submodule.coe_sub, LinearMap.sub_apply, bitSign_sub,
      hb, mul_neg_one, Finset.sum_neg_distrib] at flip
    exact neg_eq_self.mp flip

/-- Translation contributes a constant sign to each nonzero character sum. -/
private theorem translated_sum_le (h : n + 5 ≤ 2 * l) (φ : V n → V m)
    (hφ : ∀ w : V m, w ≠ 0 → (∑ x, bitSign (φ x ⬝ᵥ w)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2)
    (z : V m) (a : Dual F (V m)) (ha : a ≠ 0) :
    |∑ x, bitSign (a (φ x - z))| ≤ (2 : ℝ) ^ (l - 1) := by
  obtain ⟨w, rfl⟩ := (dotProductEquiv F (Fin m)).surjective a
  have hw := (dotProductEquiv F (Fin m)).map_ne_zero_iff.mp ha
  change |∑ x, bitSign (w ⬝ᵥ (φ x - z))| ≤ _
  simp only [dotProduct_comm w, sub_dotProduct, bitSign_sub, ← Finset.sum_mul]
  have hs : bitSign (z ⬝ᵥ w) ^ 2 = 1 := by
    unfold bitSign
    split <;> simp
  refine le_trans (b := (2 : ℝ) ^ (n / 2 + 2)) ?_ (pow_le_pow_right₀ one_le_two (by omega))
  apply abs_le_of_sq_le_sq _ (pow_nonneg zero_le_two _)
  rw [mul_pow, hs, mul_one]
  exact hφ w hw

/-- Count inputs in the affine space. The zero form contributes exactly `2 ^ n`. -/
private theorem fiber_count (φ : V n → V m) (A : Finset (V n)) (z : V m)
    (U : Submodule F (V m)) [Fintype U.dualAnnihilator] (hA : ∀ x ∈ A, φ x - z ∈ U)
    {B : ℝ} (hs : ∀ a : Dual F (V m), a ≠ 0 → |∑ x, bitSign (a (φ x - z))| ≤ B) :
    (Fintype.card U.dualAnnihilator : ℝ) * A.card ≤
      2 ^ n - B + Fintype.card U.dualAnnihilator * B := by
  let D : ℝ := Fintype.card U.dualAnnihilator
  let S := Finset.univ.filter fun x => φ x - z ∈ U
  have sub : A ⊆ S := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hA x hx⟩
  calc
    _ ≤ D * S.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card sub))
      (Nat.cast_nonneg _)
    _ = ∑ x, ∑ a : U.dualAnnihilator, bitSign (a.val (φ x - z)) := by
      simp only [annihilator_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∑ a : U.dualAnnihilator, ((if a = 0 then 2 ^ n - B else 0) + B) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a = 0
      · subst a
        simp [bitSign]
      · rw [ite_eq_right ha, zero_add]
        exact (le_abs_self _).trans (hs a.val (mt Submodule.coe_eq_zero.mp ha))
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Small nontrivial character sums force affine dimension at least `n + l` on large sets. -/
theorem span_bound {n l : ℕ} (h : n + 5 ≤ 2 * l) (hl : l ≤ n) : SpanBound n l := by
  intro φ hφ A z U hA hU
  by_contra! hdim
  let : Fintype (Dual F (V (n + n))) :=
    Fintype.ofEquiv _ (dotProductEquiv F (Fin (n + n))).toEquiv
  let D : ℝ := Fintype.card U.dualAnnihilator
  have hD : (2 : ℝ) ^ (n - l + 1) ≤ D := by
    have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    rw [finrank_pi, Fintype.card_fin] at dim
    dsimp [D]
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have pos : 0 < D := (pow_pos zero_lt_two _).trans_le hD
  have correction_lt : (2 : ℝ) ^ n - 2 ^ (l - 1) < D * 2 ^ (l - 1) := by
    calc
      _ < (2 : ℝ) ^ n := sub_lt_self _ (pow_pos zero_lt_two _)
      _ = (2 : ℝ) ^ (n - l + 1) * 2 ^ (l - 1) := by
        rw [← pow_add, show n - l + 1 + (l - 1) = n by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (pow_nonneg zero_le_two _)
  apply lt_irrefl (D * 2 ^ l)
  calc
    _ ≤ D * A.card := mul_le_mul_of_nonneg_left (by exact_mod_cast hA) pos.le
    _ ≤ 2 ^ n - 2 ^ (l - 1) + D * 2 ^ (l - 1) :=
      fiber_count φ A z U hU (translated_sum_le h φ hφ z)
    _ < D * 2 ^ (l - 1) + D * 2 ^ (l - 1) := add_lt_add_of_lt_of_le correction_lt le_rfl
    _ = _ := by rw [← mul_add, ← mul_two, ← pow_succ, show l - 1 + 1 = l by omega]

end PolynomialSums.Seventh
