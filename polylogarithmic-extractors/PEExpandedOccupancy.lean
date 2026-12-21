module

public import PELongMargin

public section
noncomputable section

/-! # The one-bit margin from two elementary exponential bounds -/

section

open Classical

namespace PolylogExtractors

namespace Tail

open Real Finset Poisson

variable {a x y : ℝ} {j : ℕ}

private theorem easy {a : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 11/20) :
    0.505 < 1-a+a*exp (-(1/(2*a^2))) := by
  have hl : -(2:ℝ) ≤ -(1/(2*a^2)) := by
    rw [neg_le_neg_iff, div_le_iff₀ (by
      have : 0 < a := by linarith
      positivity)]
    nlinarith
  have he : 1/8 < exp (-2) := by
    rw [exp_neg, ← one_div, one_div_lt_one_div (by norm_num) (exp_pos _)]
    have h : exp 2 = exp 1 ^ 2 := by simp
    rw [h]
    nlinarith [exp_pos 1, exp_one_lt_d9]
  nlinarith [he.trans_le (exp_le_exp.mpr hl)]

private theorem tangent (ha : 11/20 ≤ a) (hb : a ≤ 1) :
    0.505 < 1-a+a*exp (-(1/(2*a^2))) := by
  have hp : 0 < a := by linarith
  have hu := add_one_le_exp (1-(1/(2*a^2)))
  rw [sub_eq_add_neg, exp_add] at hu
  have h : 2-1/(2*a^2) ≤ 2.719 * exp (-(1/(2*a^2))) := by
    linarith [mul_le_mul_of_nonneg_right
      (show exp 1 ≤ 2.719 by linarith [exp_one_lt_d9])
      (exp_pos (-(1/(2*a^2)))).le]
  have ht : 0.505 < 1-a+a*((2-1/(2*a^2))/2.719) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  exact ht.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num)).mpr
      (by linarith)) hp.le) _)

/-- With one bit of accuracy, a tangent at −1 suffices down to 11/20.
    The mass at zero alone handles the remaining short interval. -/
theorem one_bit (ha : 1/2 ≤ a) (hb : a ≤ 1) (hx : 0 < x) (hu : x ≤ 1/(2*a^2)) :
    0.505 < excess a x := by
  have hp : 0 < a := by linarith
  have h := (le_total a (11/20)).elim (easy ha) (fun h => tangent h hb)
  refine h.trans_le ((add_le_add_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg hu)) hp.le) _).trans ?_)
  refine le_trans ?_ (test_le hx 0 a)
  simp [test, cdf, pois]
  linarith

end Tail
end PolylogExtractors

end

/-! ## A finite rational certificate at error one quarter -/

section

open Classical

namespace PolylogExtractors

namespace Tail

open Real Finset Poisson

variable {a x y : ℝ} {j : ℕ}

/-- A lower bound for the exponential using the logarithmic mean. -/
theorem rational_exp (hx : 0 < x) (hx' : x < 64) :
    ((64-x)/(64+x))^32 ≤ exp (-x) := by
  have hl : 0 < 64-x := by linarith
  have hr : 0 < 64+x := by positivity
  have h := log_gap hl (show 64-x < 64+x by linarith)
  rw [← log_le_log_iff (pow_pos (div_pos hl hr) _) (exp_pos _), log_pow,
    log_div hl.ne' hr.ne', log_exp]
  rw [show (64+x)+(64-x) = (128:ℝ) by ring] at h
  norm_num
  linarith

/-- Polynomial factor in the shortfall estimate with the exponential removed. -/
private def weight (j : ℕ) (a x : ℝ) : ℝ :=
  x^j / j.factorial - (1-a) * ∑ i ∈ range (j+1), x^i / i.factorial

/-- Rational inequality certifying the desired bound on one subinterval. -/
private def check (j : ℕ) (u : ℝ) : Prop :=
  let v := u + 1/64
  let t := 2/u^5
  253/1000 < 1-v+((64-t)/(64+t))^32 * weight j v t

private theorem use_test {v t : ℝ} (hv : 3/4 ≤ v) (ht : 0 < t) (ht' : t < 64)
    (h : 253/1000 < 1-v+((64-t)/(64+t))^32 * weight j v t) :
    253/1000 < excess v t := by
  have hw : 0 ≤ weight j v t := by
    by_contra! hh
    have hf : 0 ≤ ((64-t)/(64+t))^32 := by positivity
    linarith [mul_nonpos_of_nonneg_of_nonpos hf hh.le]
  have he : test j v t = 1-v + exp (-t) * weight j v t := by
    simp only [test, cdf, pois, weight, mul_div_assoc, ← mul_sum]
    ring
  refine h.trans_le ((add_le_add_right (mul_le_mul_of_nonneg_right (rational_exp ht ht') hw)
    (1-v)).trans ?_)
  rw [← he]
  exact test_le ht j _

private theorem step {u : ℝ} (hu : 3/4 ≤ u) (ha : u ≤ a) (ha' : a ≤ u+1/64)
    (hx : 0 < x) (hb : x ≤ 2/a^5) (j : ℕ) (h : check j u) :
    253/1000 < excess a x := by
  have hp : 0 < u := by linarith
  have ht : x ≤ 2/u^5 := hb.trans (by gcongr)
  have ht' : 2/u^5 < 64 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 3/4 by norm_num) hu 5]
  refine lt_of_lt_of_le (use_test (j := j) (v := u+1/64) (by linarith)
    (hx.trans_le ht) ht' h) ?_
  exact (first_anti (hx.trans_le ht) (le_trans hp.le ha) ha').trans
    (second_anti (hp.trans_le ha) hx ht)

private theorem row0 : check 6 (48/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row1 : check 5 (49/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row2 : check 5 (50/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row3 : check 5 (51/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row4 : check 4 (52/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row5 : check 4 (53/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row6 : check 4 (54/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row7 : check 3 (55/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row8 : check 3 (56/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row9 : check 3 (57/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row10 : check 3 (58/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row11 : check 2 (59/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row12 : check 2 (60/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row13 : check 2 (61/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row14 : check 2 (62/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

private theorem row15 : check 2 (63/64) := by
  norm_num [check, weight, Finset.sum_range_succ, Nat.factorial]

/-- The sixteen consecutive intervals cover the whole range. -/
theorem quarter (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hx : 0 < x) (hu : x ≤ 2/a^5) :
    253/1000 < excess a x := by
  by_cases h0 : a ≤ 49/64
  · exact step (u := 48/64) (by norm_num) (by linarith) (by linarith) hx hu 6 row0
  by_cases h1 : a ≤ 50/64
  · exact step (u := 49/64) (by norm_num) (by linarith) (by linarith) hx hu 5 row1
  by_cases h2 : a ≤ 51/64
  · exact step (u := 50/64) (by norm_num) (by linarith) (by linarith) hx hu 5 row2
  by_cases h3 : a ≤ 52/64
  · exact step (u := 51/64) (by norm_num) (by linarith) (by linarith) hx hu 5 row3
  by_cases h4 : a ≤ 53/64
  · exact step (u := 52/64) (by norm_num) (by linarith) (by linarith) hx hu 4 row4
  by_cases h5 : a ≤ 54/64
  · exact step (u := 53/64) (by norm_num) (by linarith) (by linarith) hx hu 4 row5
  by_cases h6 : a ≤ 55/64
  · exact step (u := 54/64) (by norm_num) (by linarith) (by linarith) hx hu 4 row6
  by_cases h7 : a ≤ 56/64
  · exact step (u := 55/64) (by norm_num) (by linarith) (by linarith) hx hu 3 row7
  by_cases h8 : a ≤ 57/64
  · exact step (u := 56/64) (by norm_num) (by linarith) (by linarith) hx hu 3 row8
  by_cases h9 : a ≤ 58/64
  · exact step (u := 57/64) (by norm_num) (by linarith) (by linarith) hx hu 3 row9
  by_cases h10 : a ≤ 59/64
  · exact step (u := 58/64) (by norm_num) (by linarith) (by linarith) hx hu 3 row10
  by_cases h11 : a ≤ 60/64
  · exact step (u := 59/64) (by norm_num) (by linarith) (by linarith) hx hu 2 row11
  by_cases h12 : a ≤ 61/64
  · exact step (u := 60/64) (by norm_num) (by linarith) (by linarith) hx hu 2 row12
  by_cases h13 : a ≤ 62/64
  · exact step (u := 61/64) (by norm_num) (by linarith) (by linarith) hx hu 2 row13
  by_cases h14 : a ≤ 63/64
  · exact step (u := 62/64) (by norm_num) (by linarith) (by linarith) hx hu 2 row14
  by_cases h15 : a ≤ 64/64
  · exact step (u := 63/64) (by norm_num) (by linarith) (by linarith) hx hu 2 row15
  linarith

end Tail
end PolylogExtractors

end

/-! ## The strict excess margin in the changed-evaluation converse -/

section

open Classical

namespace PolylogExtractors

/-- The excess beats the requested error by a fixed relative margin,
    including the endpoints at one and two bits of accuracy. -/
theorem Proofs.margin : ExcessMargin := by
  intro b hb
  dsimp only
  intro a x ha ha' hx hx'
  by_cases h1 : b = 1
  · subst b
    norm_num at ha hx' ⊢
    apply lt_of_le_of_lt _ (Tail.one_bit (by linarith) ha' hx _)
    · norm_num
    convert hx' using 1
    ring
  by_cases h2 : b = 2
  · subst b
    norm_num at ha hx' ⊢
    exact lt_trans (by norm_num) (Tail.quarter (by linarith) ha' hx hx')
  rw [ite_eq_right h1] at hx'
  exact Tail.many_bits (by omega) ha ha' hx hx'

end PolylogExtractors

end

/-! ## One-sided occupancy bounds at the effective entropy -/

section

namespace PolylogExtractors.Expanded
open Classical Finset ListCase

open JointChanges (Prepared)
variable {v : ListCase} {c n l m t : ℕ} {mode : Mode}
variable {F : Word v.n × Word v.n → Word l}

theorem raw_size (h : Prepared v c) :
    (2:ℝ)^v.k = 2^v.obs * 2^v.effective := by
  rw [← pow_add,add_comm v.obs,h.effective_add_obs]

theorem Protected.column_bounds (h : Prepared v c) (b : Protected v mode F) (d : v.m+1 ≤ l) :
    let M : ℝ := letters mode F
    let θ := M/2^l
    1-v.eps ≤ θ ∧ θ ≤ 1 ∧ 2^v.m ≤ M := by
  intro M θ
  have lo : 1-v.eps ≤ θ := b.range h.cap
  have top : M ≤ 2^l := by
    have a := (Labels.size mode F).2
    rw [TV.card] at a
    unfold M
    exact_mod_cast a
  refine ⟨lo,(div_le_one (by positivity)).mpr top,?_⟩
  calc
    _ = (2:ℝ)^(v.m+1)*(1/2) := by rw [pow_succ]; ring
    _ ≤ 2^l*θ := mul_le_mul (pow_le_pow_right₀ (by norm_num) d)
      (by linarith only [lo,h.eps_bound]) (by norm_num) (by positivity)
    _ = M := mul_div_cancel₀ _ (by positivity)

/-- In the mean and variance terms the observation factor cancels.
    It can only decrease the reciprocal label count. -/
theorem Protected.mean_lower (h : Prepared v c) (b : Protected v mode F) (labels : RandomRows)
    (d : l ≤ v.m+2) :
    let M : ℝ := letters mode F
    let θ := M/2^l
    1-v.eps ≤ θ → θ ≤ 1 → 2^v.m ≤ M →
      (1/(8*v.eps^2))/θ^(v.cutoff+1) < 2^v.effective/M^(v.t+1) := by
  intro M θ lo hi mp
  let U := (2:ℝ)^v.obs
  have hu : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hU : U ≠ 0 := (zero_lt_one.trans_le hu).ne'
  have hM : 0 < M := lt_of_lt_of_le (by positivity) mp
  have top : M ≤ 2^l := (div_le_one (by positivity)).mp hi
  have loss := h.image_error mp (top.trans (pow_le_pow_right₀ (by norm_num) d))
  have count : 1/(U*M^v.t) ≤ 1/M^v.t :=
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hu)
  have upper := b.attack_le (labels mode v.n v.k v.t l v.obs h.dim h.cap h.changes F)
  change excess θ (2^v.k/(M*(U*M^v.t))) - 1/(U*M^v.t) -
    Real.sqrt (U*M^v.t/2^v.k)/2 - v.t*(2/(2:ℝ)^v.n) ≤ v.eps at upper
  rw [raw_size h,mul_left_comm M U,← pow_succ',mul_div_mul_left _ _ hU,
    mul_div_mul_left _ _ hU] at upper
  by_contra! small
  have margin : 101/100*v.eps < excess θ (2^v.effective/M^(v.t+1)) :=
    Proofs.margin v.b h.accuracy θ _ lo hi (by positivity) small
  linarith only [upper,margin,loss,count]

/-- Reserving one report list removes U labels. The selected fraction is unchanged
    after cancellation, and the reciprocal count is at most the one without observations. -/
theorem Protected.reserved_bound (h : Prepared v c) (b : Protected v mode F)
    (reserved : ReservedRows)
    (two : 2 ≤ letters mode F) :
    let M : ℝ := letters mode F
    let θ := M/2^l
    let B := 1/(8*v.eps^2)
    let p := B*M*(M^v.t-1)/2^v.effective
    B*M^(v.t+1) ≤ 2^v.effective →
      1-θ + p*(excess θ B - (1-θ) - 1/(M^v.t-1)/2 - Real.sqrt (1/(B*M))/2) -
        v.t/(2:ℝ)^v.n ≤ v.eps := by
  intro M θ B p fit
  let U := (2:ℝ)^v.obs
  have hu : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hU : 0 < U := zero_lt_one.trans_le hu
  have fit' : B*M*(U*M^v.t) ≤ 2^v.k := by
    rw [raw_size h,mul_left_comm (B*M) U,mul_assoc B,← pow_succ']
    exact mul_le_mul_of_nonneg_left fit hU.le
  have upper := b.attack_le (reserved mode v.n v.k v.t l v.obs v.b
    h.dim h.cap h.changes h.accuracy F two fit')
  let H := U*M^v.t-U
  have eq : H = U*(M^v.t-1) := by rw [mul_sub,mul_one]
  have mass : B*M*H/2^v.k = p := by
    rw [eq,raw_size h,mul_left_comm (B*M) U,mul_div_mul_left _ _ hU.ne']
  change 1-θ + B*M*H/2^v.k*(excess θ B - (1-θ) - 1/H/2 - Real.sqrt (1/(B*M))/2) -
    v.t/(2:ℝ)^v.n ≤ v.eps at upper
  rw [mass] at upper
  have hM : 1 < M := by unfold M; exact_mod_cast two
  have hj : 0 < M^v.t-1 := sub_pos.mpr (one_lt_pow₀ hM (Nat.ne_of_gt h.changes))
  have count : 1/H ≤ 1/(M^v.t-1) :=
    one_div_le_one_div_of_le hj (eq.symm ▸ le_mul_of_one_le_left hj.le hu)
  have hp : 0 ≤ p := by unfold p B; positivity
  linarith only [upper,mul_le_mul_of_nonneg_left count hp]

end PolylogExtractors.Expanded

end
