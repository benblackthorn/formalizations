module

public import PEExactGridRounding
import Mathlib.Analysis.Complex.ExponentialBounds

public section
noncomputable section

/-! # Integer calibration of the selector with a-bit columns -/

section

namespace PolylogExtractors.Mosaic

/-- Largest candidate whose expected number of surviving columns reaches
the target. The comparison uses only natural numbers. -/
@[expose] def count (a s : ℕ) : ℕ :=
  ((Finset.range (a + 1)).filter fun z =>
    200 * s * (2^a)^(2^a) ≤ 2^a * (2^a - z)^(2^a)).sup id

private def score (R z : ℕ) : ℝ := R * (1 - (z : ℝ) / R)^R

private theorem test_iff {R z s : ℕ} (hR : 0 < R) (hz : z ≤ R) :
    200 * s * R^R ≤ R * (R - z)^R ↔ 200 * (s : ℝ) ≤ score R z := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  rw [score, one_sub_div hr.ne', div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr R),
    ← Nat.cast_sub hz]
  norm_cast

private theorem endpoint (a : ℕ) : score (2^a) a ≤ 1 := by
  have h : (a : ℝ) ≤ ((2^a : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
  unfold score
  refine (mul_le_mul_of_nonneg_left (Real.one_sub_div_pow_le_exp_neg h)
    (Nat.cast_nonneg _)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), Nat.cast_pow,
    Nat.cast_ofNat, ← mul_one (a : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le a

/-- Up to the midpoint, one more excluded word costs at most a factor of eight. -/
private theorem step {R z : ℕ} (hz : 2 * (z + 1) ≤ R) :
    score R z ≤ 8 * score R (z + 1) := by
  have hR : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have h : 2 * ((z : ℝ) + 1) ≤ R := by exact_mod_cast hz
  have hx : 0 ≤ 1 - (z : ℝ) / R :=
    sub_nonneg.mpr ((div_le_one hR).mpr (by linarith only [h, hR]))
  have hy : 0 ≤ 1 - ((z : ℝ) + 1) / R :=
    sub_nonneg.mpr ((div_le_one hR).mpr (by linarith only [h, hR]))
  have ratio : 1 - (z : ℝ) / R ≤ (1 + 2 / (R : ℝ)) * (1 - ((z : ℝ) + 1) / R) := by
    field_simp
    linarith only [h]
  have bound : (1 + 2 / (R : ℝ))^R ≤ 8 := by
    refine (Real.one_add_div_pow_le_exp (by linarith only [hR] : -(R : ℝ) ≤ 2)).trans ?_
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by simp]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2).trans (by norm_num)
  unfold score
  rw [Nat.cast_add, Nat.cast_one, mul_left_comm (8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hR.le
  refine (pow_le_pow_left₀ hx ratio R).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right bound (pow_nonneg hy _)

private theorem twice_le (a : ℕ) : 2 * a ≤ 2^a := by
  cases a with
  | zero => simp
  | succ n =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := n))

/-- One passes the test, the last candidate fails, and the first failure
after the maximum bounds the score from above. -/
theorem calibrate {a s : ℕ} (hs : 1 ≤ s) (ha : 4 ≤ a) (hr : 3200 * s ≤ 2^a) :
    1 ≤ count a s ∧ count a s < a ∧
    200 * (s : ℝ) ≤ 2^a * (1 - (count a s : ℝ) / 2^a)^(2^a) ∧
    (2 : ℝ)^a * (1 - (count a s : ℝ) / 2^a)^(2^a) ≤ 1600 * s := by
  let R : ℕ := 2^a
  have half : 2 * a ≤ R := twice_le a
  have hR : 0 < R := by omega
  let good := (Finset.range (a + 1)).filter fun z =>
    200 * s * R^R ≤ R * (R - z)^R
  have mem (z : ℕ) (hz : z ≤ a) : z ∈ good ↔ 200 * (s : ℝ) ≤ score R z := by
    simp only [good, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le hz, true_and]
    exact test_iff hR (by omega)
  have one : 1 ∈ good := by
    apply (mem 1 (by omega)).mpr
    have h := step (R := R) (z := 0) (by omega)
    rw [show score R 0 = (R : ℝ) by simp [score], zero_add] at h
    have large : 3200 * (s : ℝ) ≤ R := by exact_mod_cast hr
    linarith only [large, h, Nat.cast_nonneg (α := ℝ) s]
  have pos : 1 ≤ count a s := Finset.le_sup (f := id) one
  have selected : count a s ∈ good := by
    obtain ⟨z, hz, he⟩ := good.exists_mem_eq_sup ⟨1, one⟩ id
    change good.sup id ∈ good
    rw [he]
    exact hz
  have le : count a s ≤ a :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp selected).1)
  have lo := (mem _ le).mp selected
  have lt : count a s < a := by
    refine lt_of_le_of_ne le fun he => ?_
    rw [he] at lo
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith only [hs', lo.trans (endpoint a)]
  have fail : score R (count a s + 1) < 200 * (s : ℝ) := by
    apply lt_of_not_ge
    intro h
    exact Nat.not_succ_le_self (count a s) (Finset.le_sup (f := id) ((mem _ lt).mpr h))
  have hi : score R (count a s) ≤ 1600 * s := by
    refine (step (by omega)).trans ?_
    linarith only [fail]
  refine ⟨pos, lt, ?_⟩
  simpa only [score, R, Nat.cast_pow, Nat.cast_ofNat] using And.intro lo hi

end PolylogExtractors.Mosaic

end

/-! ## Bracketing the expected number of empty rows at the fine width -/

section

open Finset

namespace PolylogExtractors.Mosaic

private theorem latest_spec {R W s b : ℕ} (hR : 0 < R) (hw : R^2 ≤ W) (hs : 1 ≤ s)
    (hb : b ≤ W) (start : 200*(s:ℝ) ≤ expected R W b) :
    let n := latest R W s (W+1)
    b ≤ n ∧ n < W ∧ 200*(s:ℝ) ≤ expected R W n ∧ expected R W n ≤ 400*(s:ℝ) := by
  intro n
  have pos : 0 < W := (pow_pos hR 2).trans_le hw
  let good := (range (W+1)).filter fun z => 200*s*W^R ≤ R*(W-z)^R
  have mem (z : ℕ) (hz : z ≤ W) : z ∈ good ↔ 200*(s:ℝ) ≤ expected R W z := by
    simp only [good,mem_filter,mem_range,Nat.lt_succ_of_le hz,true_and]
    exact passes_iff pos hz
  have first := (mem b hb).mpr start
  have lower : b ≤ n := le_sup (f := id) first
  have selected : n ∈ good := by
    obtain ⟨z,hz,eq⟩ := good.exists_mem_eq_sup ⟨b,first⟩ id
    change good.sup id ∈ good
    rw [eq]
    exact hz
  have le : n ≤ W := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp selected).1)
  have lo := (mem _ le).mp selected
  have one : (1:ℝ) ≤ s := by exact_mod_cast hs
  have lt : n < W := by
    refine lt_of_le_of_ne le fun eq => ?_
    have bad : expected R W n = 0 := by
      rw [eq,expected,div_self (by positivity),sub_self,zero_pow hR.ne',mul_zero]
    linarith only [bad,one,lo]
  have fail : expected R W (n+1) < 200*(s:ℝ) := by
    refine lt_of_not_ge fun h => Nat.not_succ_le_self n ?_
    exact le_sup (f := id) ((mem _ lt).mpr h)
  refine ⟨lower,lt,lo,?_⟩
  linarith only [rounding_step hw lt,fail,one]

/-- The coarser search provides one admissible candidate on the fine grid.
The final maximum is taken over *all* multiples of 2^(-3*a). -/
theorem bracket {a s : ℕ} (hs : 1 ≤ s) (ha : 4 ≤ a) (size : 3200*s ≤ 2^a) :
    (2^a)^2 ≤ numerator a s ∧ numerator a s < 2^(3*a) ∧
    200*(s:ℝ) ≤ expected (2^a) (2^(3*a)) (numerator a s) ∧
      expected (2^a) (2^(3*a)) (numerator a s) ≤ 400*(s:ℝ) := by
  let R := 2^a
  let b := R^2 * count a s
  obtain ⟨h1,h2,h3,_⟩ := calibrate hs ha size
  have hR : 0 < R := by unfold R; positivity
  have cube : 2^(3*a) = R^2 * R := by rw [mul_comm 3,pow_mul]; rfl
  have low : R^2 ≤ b := Nat.le_mul_of_pos_right _ h1
  have high : b ≤ 2^(3*a) := by
    rw [cube]
    exact Nat.mul_le_mul_left _ (h2.trans (Nat.lt_two_pow_self (n := a))).le
  have start : 200*(s:ℝ) ≤ expected R (2^(3*a)) b := by
    have ratio : (b:ℝ) / ↑(2^(3*a):ℕ) = (count a s:ℝ) / R := by
      rw [cube]
      unfold b
      push_cast
      exact mul_div_mul_left _ _ (by positivity)
    rw [expected,ratio]
    simpa only [R,Nat.cast_pow,Nat.cast_ofNat] using h3
  obtain ⟨h,rest⟩ := latest_spec hR (low.trans high) hs high start
  exact ⟨low.trans h,rest⟩

end PolylogExtractors.Mosaic

end
