module

public import PSSignData
import PSRare
import Mathlib.Analysis.Complex.Exponential

/-! Exponential moments of sums of independent binary signs. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem bit_exp_sum (a : F) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ y : F, Real.exp (t * bitSign (a + y) - t ^ 2)) ≤ 2 := by
  calc
    _ = ∑ y : F, Real.exp (t * bitSign y - t ^ 2) :=
      Equiv.sum_comp (Equiv.addLeft a) (fun y => Real.exp (t * bitSign y - t ^ 2))
    _ = (Real.exp t + Real.exp (-t)) / Real.exp (t ^ 2) := by
      rw [show (Finset.univ : Finset F) = {0, 1} by decide]
      simp [bitSign, Real.exp_sub, add_div]
    _ ≤ 2 := by
      have hp := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
      have hn := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg]))).2
      rw [neg_sq] at hn
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp (t ^ 2)]

private theorem sign_exp_sum {I : Type} [Fintype I] (σ : I → F) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ x : I → F, Real.exp (t * (∑ i, bitSign (σ i + x i)) - Fintype.card I * t ^ 2)) ≤
      Fintype.card (I → F) := by
  let w (i : I) (y : F) := Real.exp (t * bitSign (σ i + y) - t ^ 2)
  calc
    _ = ∑ x : I → F, ∏ i, w i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [w, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∏ i, ∑ y, w i y := (Fintype.prod_sum w).symm
    _ ≤ ∏ _i : I, (2 : ℝ) := by
      exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun y _ => Real.exp_nonneg _)
        (fun i _ => bit_exp_sum (σ i) ht)
    _ = _ := by simp [ZMod.card]

private theorem rare_of_exp_sum {α : Type} [Fintype α] (q : ℕ) (u : α → ℝ)
    (hu : (∑ x, Real.exp (u x)) ≤ Fintype.card α) :
    Rare (fun x => (q : ℝ) ≤ u x) q := by
  have htwo : 2 ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hpow : (2 : ℝ) ^ q ≤ Real.exp q := by
    simpa only [← Real.exp_natCast_mul, mul_one] using pow_le_pow_left₀ zero_le_two htwo q
  rw [Rare, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.cast_le (α := ℝ),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans ?_ hu
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun x _ _ => Real.exp_nonneg (u x)))
  intro x hx
  exact hpow.trans (Real.exp_le_exp.mpr (Finset.mem_filter.mp hx).2)

private theorem tilt_threshold {m N b k : ℕ} (hm : m ≤ N) (hk : k * 2 ^ (2 * b + 4) ≤ N) :
    let t : ℝ := 1 / 2 ^ (b + 1)
    (k : ℝ) ≤ t * (N / 2 ^ b) - m * t ^ 2 := by
  intro t
  calc
    (k : ℝ) ≤ N * t ^ 2 := by
      dsimp [t]
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← pow_mul]
      have he : (b + 1) * 2 ≤ 2 * b + 4 := by omega
      exact_mod_cast (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide) he)).trans hk
    _ = t * (N / 2 ^ b) - N * t ^ 2 := by
      dsimp [t]
      rw [pow_succ]
      ring
    _ ≤ _ := sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (sq_nonneg t))

/-- The two tails of a signed sum of fair bits cost one extra bit in the exponent. -/
theorem sign_tail : SignTail := by
  intro I _ N b q hI hN σ
  let t : ℝ := 1 / 2 ^ (b + 1)
  have ht : 0 ≤ t := by positivity
  have ht₁ : |t| ≤ 1 := by
    rw [abs_of_nonneg ht]
    exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  let slope (s : Bool) := if s then t else -t
  let S (x : I → F) := ∑ i, bitSign (σ i + x i)
  refine rare_cover (k := q + 1) (fun s x =>
    ((q + 1 : ℕ) : ℝ) ≤ slope s * S x - Fintype.card I * (slope s) ^ 2) ?_ ?_ ?_
  · intro x hx
    have lower : ((q + 1 : ℕ) : ℝ) ≤ t * |S x| - Fintype.card I * t ^ 2 :=
      (tilt_threshold hI hN).trans (sub_le_sub (mul_le_mul_of_nonneg_left hx.le ht) le_rfl)
    rcases le_total 0 (S x) with h | h
    · exact ⟨true, by simpa [slope, abs_of_nonneg h] using lower⟩
    · exact ⟨false, by simpa [slope, abs_of_nonpos h] using lower⟩
  · intro s
    refine rare_of_exp_sum (q + 1) _ (sign_exp_sum σ ?_)
    cases s <;> simpa [slope] using ht₁
  · simp [pow_succ, mul_comm]

end PolynomialSums
