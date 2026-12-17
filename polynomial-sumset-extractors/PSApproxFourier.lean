module

public import PSApproxData
public import PSDifference
import PSUniformMean
import PSEvalProofs

/-! Fourier expansion of mask costs and correlation along one random column. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {α β : Type} [Fintype α] [Fintype β]

private theorem abs_mean_le [Nonempty α] {u : α → ℝ} {c : ℝ} (h : ∀ x, |u x| ≤ c) :
    |uniformMean u| ≤ c := by
  refine le_trans ?_ (mean_le h)
  rw [uniformMean, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card α from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem mean_sum (u : α → β → ℝ) :
    (uniformMean fun x => ∑ y, u x y) = ∑ y, uniformMean fun x => u x y := by
  simp only [uniformMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem mean_mul_right (u : α → ℝ) (c : ℝ) :
    (uniformMean fun x => u x * c) = uniformMean u * c := by
  rw [uniformMean, uniformMean, ← Finset.sum_mul, div_mul_eq_mul_div]

private theorem sign_pair (x y : F) : bitSign x * bitSign y = bitSign (x - y) := by
  have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl <;> simp [bitSign]

/-- A translation in a coordinate where the word is nonzero reverses every sign. -/
private theorem sum_character [DecidableEq α] (v : α → F) :
    (∑ u : α → F, bitSign (u ⬝ᵥ v)) =
      if v = 0 then (Fintype.card (α → F) : ℝ) else 0 := by
  split
  · subst v
    simp [bitSign]
  · rename_i hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    have flip := Equiv.sum_comp (Equiv.subRight (Pi.single i 1 : α → F))
      (fun u => bitSign (u ⬝ᵥ v))
    have hs : bitSign (v i) = -1 := ite_eq_right hi
    simp only [Equiv.subRight_apply, sub_dotProduct, single_one_dotProduct,
      ← sign_pair, hs, mul_neg_one, Finset.sum_neg_distrib] at flip
    exact neg_eq_self.mp flip

variable {n d s : ℕ}

private def fourierCoeff (B : (V s → F) → ℝ) (C : V s → F) : ℝ :=
  uniformMean fun g => B g * bitSign (C ⬝ᵥ g)

private theorem coeff_bound {B : (V s → F) → ℝ} (hB : ∀ g, 0 ≤ B g ∧ B g ≤ 1)
    (C : V s → F) : |fourierCoeff B C| ≤ 1 := by
  apply abs_mean_le
  intro g
  rw [abs_mul, abs_of_nonneg (hB g).1]
  unfold bitSign
  split <;> simpa using (hB g).2

/-- Fourier inversion on all truth tables, including those outside the degree class. -/
private theorem cost_expansion (B : (V s → F) → ℝ) (g : V s → F) :
    (∑ C, fourierCoeff B C * bitSign (C ⬝ᵥ g)) = B g := by
  have hcard : (Fintype.card (V s → F) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [fourierCoeff, ← mean_mul_right]
  rw [← mean_sum]
  simp only [mul_assoc, sign_pair, ← dotProduct_sub, ← Finset.mul_sum]
  simp only [sum_character (α := V s), sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, uniformMean, mul_div_cancel_right₀ _ hcard]

private def firstMoment (C : V s → F) : V s := ∑ w, C w • w

private theorem linear_character (C g : V s → F) :
    (uniformMean fun l : V s => bitSign (C ⬝ᵥ fun w => g w + l ⬝ᵥ w)) =
      if firstMoment C = 0 then bitSign (C ⬝ᵥ g) else 0 := by
  have phase (l : V s) :
      (C ⬝ᵥ fun w => g w + l ⬝ᵥ w) = C ⬝ᵥ g - l ⬝ᵥ firstMoment C := by
    change C ⬝ᵥ (g + fun w => l ⬝ᵥ w) = _
    rw [CharTwo.sub_eq_add, dotProduct_add]
    simp only [firstMoment, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rfl
  simp only [phase, ← sign_pair, mean_mul_left]
  rw [uniformMean, sum_character]
  split
  · rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  · rw [zero_div, mul_zero]

/-- Averaging over linear additions keeps precisely the zero first moments. -/
private theorem cost_difference (B : (V s → F) → ℝ) (g : V s → F) :
    B g - (uniformMean fun l : V s => B (fun w => g w + l ⬝ᵥ w)) =
      ∑ C, (if firstMoment C = 0 then 0 else fourierCoeff B C) * bitSign (C ⬝ᵥ g) := by
  simp only [← cost_expansion B, mean_sum, mean_mul_left, linear_character]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  split <;> simp

private theorem mean_cost_le [Nonempty α] {B : (V s → F) → ℝ} (hB : ∀ g, 0 ≤ B g ∧ B g ≤ 1)
    (G : α → V s → F) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hlinear : ∀ x, (uniformMean fun l : V s => B (fun w => G x w + l ⬝ᵥ w)) ≤ ε)
    (hbias : ∀ C, firstMoment C ≠ 0 → |uniformMean fun x => bitSign (C ⬝ᵥ G x)| ≤ δ) :
    (uniformMean fun x => B (G x)) ≤ 2 ^ (2 ^ s) * δ + ε := by
  have diff (u v : α → ℝ) : uniformMean u - uniformMean v = uniformMean fun x => u x - v x := by
    rw [uniformMean, uniformMean, uniformMean, Finset.sum_sub_distrib, sub_div]
  refine le_trans ?_ (add_le_add le_rfl (mean_le hlinear))
  rw [← sub_le_iff_le_add, diff]
  simp only [cost_difference, mean_sum, mean_mul_left]
  calc
    _ ≤ ∑ _C : V s → F, δ := by
      refine Finset.sum_le_sum fun C _ => ?_
      split
      · rwa [zero_mul]
      · rename_i hC
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_bound hB C)).trans (hbias C hC)
    _ = _ := by simp

private theorem eval_bit_translate (hdrop : EvalShiftDrop) (f : Coeff n (d + 2))
    (z : V n) (t : F) :
    ∃ p : Coeff n (d + 1), ∀ x, eval f (z + t • x) = t * eval f x + eval p x := by
  rcases (show ∀ b : F, b = 0 ∨ b = 1 by decide) t with rfl | rfl
  · let unit : Term n (d + 1) := ⟨∅, Nat.zero_le _⟩
    refine ⟨Pi.single unit (eval f z), fun x => ?_⟩
    simp [eval, Pi.single_apply, unit, mon]
  · obtain ⟨p, hp⟩ := hdrop n (d + 1) f z
    refine ⟨p, fun x => ?_⟩
    rw [one_smul, one_mul, hp, add_comm z x, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

/-- An odd number of translates leaves one copy of the top degree part. -/
private theorem column_phase (hdrop : EvalShiftDrop) (f : Coeff n (d + 2))
    (z : V s → V n) (C : V s → F) (j : Fin s) (hj : firstMoment C j = 1) :
    ∃ p : Coeff n (d + 1), ∀ x,
      (C ⬝ᵥ fun w => eval f (z w + w j • x)) = eval f x + eval p x := by
  choose p hp using fun w => eval_bit_translate hdrop f (z w) (w j)
  refine ⟨∑ w, C w • p w, fun x => ?_⟩
  simp only [firstMoment, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  rw [eval_sum_smul Finset.univ C p x]
  simp only [dotProduct, hp, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
    hj, one_mul]

private theorem mean_shift [AddCommGroup α] [Nonempty β] (u : α → ℝ) (v : β → α) :
    uniformMean u = uniformMean fun a => uniformMean fun b => u (a + v b) := by
  have shift (b : β) : (uniformMean fun a => u (a + v b)) = uniformMean u := by
    unfold uniformMean
    exact congrArg (· / (Fintype.card α : ℝ)) (Equiv.sum_comp (Equiv.addRight (v b)) u)
  rw [mean_swap]
  simp only [shift, mean_const]

private theorem shift_column (U : Fin s → V n) (a x : V n) (j : Fin s) (w : V s) :
    (a + ∑ i, w i • (U + (Pi.single j x : Fin s → V n)) i) =
      (a + ∑ i, w i • U i) + w j • x := by
  simp [Pi.single_apply, smul_add, Finset.sum_add_distrib, smul_ite, add_assoc]

/-- Varying one column bounds every character with nonzero first moment. -/
private theorem column_bias (hdrop : EvalShiftDrop) (f : Coeff n (d + 2)) {δ : ℝ}
    (h : ∀ p : Coeff n (d + 1), |uniformMean fun x => bitSign (eval f x + eval p x)| ≤ δ)
    (a : V n) (C : V s → F) (hC : firstMoment C ≠ 0) :
    |uniformMean fun U : Fin s → V n =>
      bitSign (C ⬝ᵥ fun w => eval f (a + ∑ i, w i • U i))| ≤ δ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hC
  have odd : firstMoment C j = 1 := (show ∀ t : F, t ≠ 0 → t = 1 by decide) _ hj
  rw [mean_shift _ (fun x : V n => Pi.single j x)]
  apply abs_mean_le
  intro U
  obtain ⟨p, hp⟩ := column_phase hdrop f (fun w => a + ∑ i, w i • U i) C j odd
  simp only [shift_column, hp]
  exact h p

private theorem affine_table (f : Coeff n d) (a : V n) (U : Fin s → V n) :
    ∃ g : Coeff s d, ∀ w, eval g w = eval f (a + ∑ i, w i • U i) := by
  let L : V s →ₗ[F] V n := ∑ i, (LinearMap.proj i : V s →ₗ[F] F).smulRight (U i)
  obtain ⟨g, hg⟩ := exists_eval_comp_affine f (AffineMap.const F (V s) a + L.toAffineMap)
  refine ⟨g, fun w => ?_⟩
  rw [hg]
  change eval f (a + L w) = _
  simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

private theorem cost_scale (s b : ℕ) :
    2 ^ (2 ^ s) * (1 / (2 : ℝ) ^ (b + 2 + 2 ^ s)) + 1 / (2 : ℝ) ^ (b + 2) =
      1 / (2 : ℝ) ^ (b + 1) := by
  rw [pow_add (2 : ℝ) (b + 2), ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero),
    ← two_mul, pow_succ (2 : ℝ) (b + 1), ← div_div, mul_div_cancel₀ _ two_ne_zero]

/-- Unless a lower-degree polynomial correlates with the input, a random affine
section has small mean cost. The columns need not be linearly independent. -/
theorem mask_fourier : EvalShiftDrop → MaskFourier := by
  intro hdrop n d s b B hB hlinear f
  refine or_iff_not_imp_left.mpr fun h => ?_
  have small (p : Coeff n (d + 1)) :
      |uniformMean fun x => bitSign (eval f x + eval p x)| ≤ 1 / (2 : ℝ) ^ (b + 2 + 2 ^ s) :=
    le_of_not_ge fun hlarge => h ⟨p, hlarge⟩
  unfold randomMaskMean
  rw [mean_swap, ← cost_scale s b]
  apply mean_le
  intro a
  refine mean_cost_le hB (fun (U : Fin s → V n) w => eval f (a + ∑ i, w i • U i))
    (one_div_pos.mpr (pow_pos zero_lt_two _)).le ?_ (column_bias hdrop f small a)
  intro U
  obtain ⟨g, hg⟩ := affine_table f a U
  simp only [← hg]
  exact hlinear g

end PolynomialSums
