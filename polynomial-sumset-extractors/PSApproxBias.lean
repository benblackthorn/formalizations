module

public import PSApproxData
public import PSDifference
import PSEvalProofs
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Approximation by a majority of shifted differences or by an affine mask split. -/

public section
noncomputable section
open Classical
open scoped BigOperators
namespace PolynomialSums

variable {n d r : ℕ}

private theorem shifted_responses (drop : EvalShiftDrop) (f : Coeff n (d + 2))
    (p : Coeff n (d + 1)) :
    ∃ q : V n → Coeff n (d + 1), ∀ x,
      (𝔼 a, bitSign (eval (q a) x)) =
        (𝔼 z, bitSign (eval f z + eval p z)) * bitSign (eval f x) := by
  choose diff hdiff using drop n (d + 1) f
  choose shift hshift using fun a : V n =>
    exists_eval_comp_affine p (AffineEquiv.vaddConst F a).toAffineMap
  refine ⟨fun a => diff a + shift a, fun x => ?_⟩
  rw [Finset.expect_mul]
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun a => ?_
  have hadd : eval (diff a + shift a) x = eval (diff a) x + eval (shift a) x := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd, hdiff, hshift]
  change bitSign (eval f (x + a) + eval f x + eval p (x + a)) =
    bitSign (eval f (x + a) + eval p (x + a)) * bitSign (eval f x)
  rw [add_right_comm]
  have binary : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases binary (eval f (x + a) + eval p (x + a)) with h | h <;>
    rcases binary (eval f x) with hx | hx <;>
    simp [h, hx, bitSign, CharTwo.add_self_eq_zero]

private theorem add_response_bound (u : V n → F) {m : ℝ} (hm : (𝔼 a, bitSign (u a)) = m)
    (t : ℝ) : (𝔼 a, (bitSign (u a) + t) ^ 2) ≤ 1 + (m + t) ^ 2 := by
  have unit (z : F) : bitSign z ^ 2 = 1 := by
    unfold bitSign
    split <;> norm_num
  simp only [add_sq, unit, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.expect_mul, ← Finset.mul_expect, hm]
  linarith [sq_nonneg m]

private theorem response_variance (u : V n → F) {m : ℝ} (hm : (𝔼 a, bitSign (u a)) = m)
    (r : ℕ) :
    (𝔼 A : Fin r → V n, ((∑ i, bitSign (u (A i))) - r * m) ^ 2) ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let cons := Fin.consEquiv (fun _ : Fin (r + 1) => V n)
    rw [← Fintype.expect_equiv cons _ _ (fun _ => rfl), ← Finset.univ_product_univ,
      Finset.expect_product, Finset.expect_comm]
    simp only [cons, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Nat.cast_succ, add_sub_assoc]
    calc
      _ ≤ 𝔼 A : Fin r → V n, (1 + ((∑ i, bitSign (u (A i))) - r * m) ^ 2) := by
        apply Finset.expect_le_expect
        intro A _
        refine (add_response_bound u hm _).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, add_comm]
        exact add_le_add_left ih 1

private def majority (μ : ℝ) (v : V r) : F :=
  if 0 ≤ μ * ∑ i, bitSign (v i) then 0 else 1

private theorem wrong_majority (μ : ℝ) (v : V r) (z : F) (h : majority μ v ≠ z) :
    (r * μ) ^ 2 ≤ ((∑ i, bitSign (v i)) - r * (μ * bitSign z)) ^ 2 := by
  let t := ∑ i, bitSign (v i)
  change (if 0 ≤ μ * t then (0 : F) else 1) ≠ z at h
  change (r * μ) ^ 2 ≤ (t - r * (μ * bitSign z)) ^ 2
  split at h
  · rename_i ht
    rw [bitSign, ite_eq_right h.symm, mul_neg_one]
    linarith only [sq_nonneg t, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) ht]
  · rename_i ht
    have binary : ∀ y : F, y = 0 ∨ y = 1 := by decide
    rw [(binary z).resolve_right h.symm, bitSign, ite_eq_left rfl, mul_one]
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (le_of_not_ge ht)
    linarith only [sq_nonneg t, hmul]

private theorem margin_bound {μ : ℝ} {b e : ℕ}
    (hr : r = 2 ^ (2 * e + b)) (hμ : 1 / (2 : ℝ) ^ e ≤ |μ|) :
    (r : ℝ) * 2 ^ b ≤ (r * μ) ^ 2 := by
  have size : (r : ℝ) = ((2 : ℝ) ^ e) ^ 2 * 2 ^ b := by
    rw [hr, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm 2 e, pow_mul]
  have lower : (1 / (2 : ℝ) ^ e) ^ 2 ≤ μ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hμ 2
  rw [mul_pow]
  calc
    _ = (r : ℝ) ^ 2 * (1 / (2 : ℝ) ^ e) ^ 2 := by rw [size]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (sq_nonneg _)

private theorem majority_error (u : V n → F) (z : F) {μ : ℝ} {b : ℕ}
    (hr : 0 < r) (hmargin : (r : ℝ) * 2 ^ b ≤ (r * μ) ^ 2)
    (hu : (𝔼 a, bitSign (u a)) = μ * bitSign z) :
    (𝔼 A : Fin r → V n, if majority μ (fun i => u (A i)) ≠ z then (1 : ℝ) else 0) ≤
      1 / (2 : ℝ) ^ b := by
  have rpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ rpos,
    mul_left_comm (r : ℝ), mul_one, Finset.expect_mul]
  refine le_trans (Finset.expect_le_expect ?_) (response_variance u hu r)
  intro A _
  split
  · rename_i h
    rw [one_mul]
    exact hmargin.trans (wrong_majority μ (fun i => u (A i)) z h)
  · rw [zero_mul]
    exact sq_nonneg _

/-- At correlation at least 2⁻ᵉ, the sign-corrected majority of 2^(2e+b) lower-degree
responses has error at most 2⁻ᵇ for some fixed list of shifts. -/
theorem correlation_approximation : EvalShiftDrop → CorrelationApproximation := by
  intro drop b e
  let r := 2 ^ (2 * e + b)
  have hr : 0 < r := Nat.two_pow_pos _
  refine ⟨r, hr, ?_⟩
  intro n d f p hp
  let μ := 𝔼 z, bitSign (eval f z + eval p z)
  have hμ : 1 / (2 : ℝ) ^ e ≤ |μ| := by
    unfold μ
    rw [Fintype.expect_eq_sum_div_card]
    exact hp
  obtain ⟨q, hq⟩ := shifted_responses drop f p
  let wrong (A : Fin r → V n) (x : V n) :=
    majority μ (fun i => eval (q (A i)) x) ≠ eval f x
  have avg : (𝔼 A, 𝔼 x, if wrong A x then (1 : ℝ) else 0) ≤ 1 / (2 : ℝ) ^ b := by
    rw [Finset.expect_comm]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    exact majority_error (fun a => eval (q a) x) (eval f x) hr (margin_bound rfl hμ) (hq x)
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty avg
  refine ⟨fun i => q (A i), majority μ, ?_⟩
  change (Nat.card {x // wrong A x} : ℝ) / 2 ^ n ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole] at hA
  simpa using hA

/-- A small average mask cost gives either lower-degree approximation or a good split. -/
theorem weak_approximation :
    SmallMaskCost → MaskFourier → MaskSplitting → CorrelationApproximation → WeakApproximation := by
  intro cost fourier splitMask approx d b _ _
  obtain ⟨s, hs, B, hB, hsmall⟩ := cost (d + 2) (b + 2) (by omega) (by omega)
  obtain ⟨r, hr, happ⟩ := approx b (b + 2 + 2 ^ s)
  refine ⟨s, r, hs, hr, B, hB, ?_⟩
  intro n hn f
  rcases fourier n d s b B hB.1 hsmall f with ⟨p, hp⟩ | hmean
  · exact Or.inl (happ n d f p hp)
  · exact Or.inr (splitMask n s b hn B (eval f) (fun g => (hB.1 g).1) hmean)

end PolynomialSums
