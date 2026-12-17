module

public import PSGridCountData
import PSExtractionSign
import Mathlib.Basic.Complex.BigOperators

/-! From signed tests on uniform sets to weighted bias and grid agreement. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n k : ℕ}

private theorem top_scores (hkn : k ≤ n) (score : V n → ℝ) :
    ∃ (A : Finset (V n)) (c : ℝ), A.card = 2 ^ k ∧
      (∀ x ∈ A, c ≤ score x) ∧ ∀ x ∉ A, score x ≤ c := by
  have hsize : 2 ^ k ≤ (Finset.univ : Finset (V n)).card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hkn
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image _ (fun S => ∑ x ∈ S, score x)
    (Finset.powersetCard_nonempty.mpr hsize)
  have hcard := (Finset.mem_powersetCard.mp hA).2
  have hpos : 0 < A.card := hcard.symm ▸ Nat.two_pow_pos k
  obtain ⟨z, hz, hmin⟩ := A.exists_min_image score (Finset.card_pos.mp hpos)
  refine ⟨A, score z, hcard, hmin, ?_⟩
  intro x hx
  have hnew : x ∉ A.erase z := fun h => hx (Finset.mem_of_mem_erase h)
  have hswap := hmax (insert x (A.erase z)) (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_add_one hz, hcard]⟩)
  rw [Finset.sum_insert hnew, ← Finset.add_sum_erase A score hz] at hswap
  exact le_of_add_le_add_right hswap

/-- After subtracting the least selected score, points outside the set contribute
nonpositively and the point mass bound controls each selected term. -/
private theorem law_le_top_mean (hkn : k ≤ n) (p : Law n) (hp : p.MinEntropyAtLeast k)
    (score : V n → ℝ) :
    ∃ A : Finset (V n), A.card = 2 ^ k ∧ (∑ x, p.mass x * score x) ≤ gridMean A score := by
  obtain ⟨A, c, hcard, hin, hout⟩ := top_scores hkn score
  have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (hcard.symm ▸ Nat.two_pow_pos k)
  have hcenter : (∑ x, p.mass x * (score x - c)) * A.card ≤ ∑ x ∈ A, (score x - c) := by
    calc
      _ ≤ (∑ x ∈ A, p.mass x * (score x - c)) * A.card := by
        refine mul_le_mul_of_nonneg_right ?_ hpos.le
        refine Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ A) ?_
        exact fun x _ hx => mul_nonpos_of_nonneg_of_nonpos (p.nonneg x) (sub_nonpos.mpr (hout x hx))
      _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x hx => ?_
        rw [mul_right_comm, hcard, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (hin x hx)) (hp x)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.total, one_mul,
    Finset.sum_const, nsmul_eq_mul, sub_mul, mul_comm c, sub_le_sub_iff_right] at hcenter
  exact ⟨A, hcard, (le_div_iff₀ hpos).mpr hcenter⟩

private theorem signed_flat_mean (hkn : k ≤ n) (p : Law n) (hp : p.MinEntropyAtLeast k)
    (w score : V n → ℝ) (hw : ∀ x, |w x| ≤ 1) :
    ∃ (A : Finset (V n)) (r : V n → F), A.card = 2 ^ k ∧
      |∑ x, p.mass x * w x * score x| ≤ gridMean A (fun x => bitSign (r x) * score x) := by
  obtain ⟨A, hcard, hmean⟩ := law_le_top_mean hkn p hp (fun x => |score x|)
  let r (x : V n) : F := if 0 ≤ score x then 0 else 1
  have hsign (x : V n) : bitSign (r x) * score x = |score x| := by
    by_cases hx : 0 ≤ score x
    · simp [r, bitSign, hx, abs_of_nonneg hx]
    · simp [r, bitSign, hx, abs_of_neg (lt_of_not_ge hx)]
  refine ⟨A, r, hcard, ?_⟩
  simp only [hsign]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hmean)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (p.nonneg x)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p.nonneg x) (hw x)) (abs_nonneg _)

private theorem signed_cell (a r s : F) :
    bitSign s * (bitSign r * bitSign a) = bitSign (a + r + s) := by
  have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary r with rfl | rfl <;>
    rcases binary s with rfl | rfl <;> simp [bitSign, show (1 : F) + 1 = 0 by decide]

/-- Select rows against the second law, then columns against those signed rows. -/
private theorem real_bias_le {D e : ℕ} {g : V n → V n → F} {f : Coeff n D}
    (hkn : k ≤ n) (hflat : GridFlatTest k e g f) (p q : Law n)
    (hp : p.MinEntropyAtLeast k) (hq : q.MinEntropyAtLeast k)
    (L : V n →ₗ[F] V n →ₗ[F] F) (u v : V n → ℝ)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) :
    |∑ x, ∑ y, p.mass x * q.mass y * u x * v y *
      bitSign (eval f (x + y) + g x y + L x y)| ≤ 8 / (2 : ℝ) ^ e := by
  let phase (x y : V n) := eval f (x + y) + g x y + L x y
  let row (x : V n) := ∑ y, q.mass y * v y * bitSign (phase x y)
  obtain ⟨A, r, hA, hrow⟩ := signed_flat_mean hkn p hp u row hu
  let col (y : V n) := ∑ x ∈ A, bitSign (r x) * bitSign (phase x y)
  obtain ⟨B, s, hB, hcol⟩ := signed_flat_mean hkn q hq v col hv
  refine le_trans ?_ (hflat A B hA hB L r s)
  calc
    _ = |∑ x, p.mass x * u x * row x| := by
      simp only [row, phase, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ac_rfl
    _ ≤ gridMean A (fun x => bitSign (r x) * row x) := hrow
    _ = (∑ y, q.mass y * v y * col y) / A.card := by
      simp only [gridMean, row, col, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      ac_rfl
    _ ≤ gridMean B (fun y => bitSign (s y) * col y) / A.card :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans hcol) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [gridMean, col, Finset.mul_sum, signed_cell, phase]
      rw [Finset.sum_comm, div_div, mul_comm (B.card : ℝ)]

/-- A signed test on uniform sets at exponent `b + 5` bounds the weighted bias
at exponent `b` for independent sources of min-entropy at least `k`. -/
theorem grid_flat_transfer : GridFlatTransfer := by
  intro n D k b hkn g f hflat p q hp hq u v hu hv L
  have bound := real_bias_le hkn hflat p q hp hq L
  have ure (x : V n) : |(u x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hu x)
  have uim (x : V n) : |(u x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hu x)
  have vre (y : V n) : |(v y).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hv y)
  have vim (y : V n) : |(v y).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hv y)
  let δ := 8 / (2 : ℝ) ^ (b + 5)
  calc
    _ ≤ (δ + δ) + (δ + δ) := by
      unfold weightedBias
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add,
        sub_zero, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      exact add_le_add
        ((abs_sub _ _).trans (add_le_add (bound _ _ ure vre) (bound _ _ uim vim)))
        ((abs_add_le _ _).trans (add_le_add (bound _ _ ure vim) (bound _ _ uim vre)))
    _ = 1 / (2 : ℝ) ^ b := by
      dsimp only [δ]
      rw [pow_add]
      ring

private theorem grid_sign_sum {ι : Type} (S : Finset ι) (phase : ι → F) :
    ∑ z ∈ S, bitSign (phase z) = 2 * ((S.filter fun z => phase z = 0).card : ℝ) - S.card := by
  have sign (a : F) : bitSign a = 2 * (if a = 0 then (1 : ℝ) else 0) - 1 := by
    unfold bitSign
    split <;> norm_num
  simp only [sign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Unit weights on uniform inputs bound the number of zeros on any large grid. -/
theorem grid_agreement_of_bias {n D k b : ℕ} {g : V n → V n → F} {f : Coeff n D}
    (h : WeightedSumTest k b g f) : GridAgreement k b g f := by
  intro X Y hX hY L
  obtain ⟨p, hp, avgX⟩ := uniform_law X hX
  obtain ⟨q, hq, avgY⟩ := uniform_law Y hY
  let phase (z : V n × V n) := eval f (z.1 + z.2) + g z.1 z.2 + L z.1 z.2
  have unit : ‖(1 : ℂ)‖ ≤ 1 := by simp [Complex.norm_def]
  have bound := h p q hp hq (fun _ => 1) (fun _ => 1) (fun _ => unit) (fun _ => unit) L
  unfold weightedBias at bound
  have mean := (Complex.re_le_norm _).trans bound
  simp only [mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re] at mean
  simp only [mul_assoc, ← Finset.mul_sum, avgY, avgX] at mean
  have signed :
      (∑ z ∈ X ×ˢ Y, bitSign (phase z)) / ((X.card : ℝ) * Y.card) ≤ 1 / (2 : ℝ) ^ b := by
    rw [Finset.sum_product]
    simpa only [div_eq_inv_mul, ← Finset.mul_sum, ← mul_assoc, ← mul_inv] using mean
  have posX : (0 : ℝ) < X.card := Nat.cast_pos.mpr ((Nat.two_pow_pos k).trans_le hX)
  have posY : (0 : ℝ) < Y.card := Nat.cast_pos.mpr ((Nat.two_pow_pos k).trans_le hY)
  rw [grid_sign_sum, Finset.card_product, Nat.cast_mul,
    div_le_div_iff₀ (mul_pos posX posY) (pow_pos zero_lt_two _), one_mul,
    mul_comm _ ((2 : ℝ) ^ b), mul_sub, ← mul_assoc, ← pow_succ, sub_le_iff_le_add,
    add_comm ((X.card : ℝ) * Y.card), ← add_one_mul, ← mul_assoc ((2 : ℝ) ^ b + 1)] at signed
  exact_mod_cast signed

end PolynomialSums
