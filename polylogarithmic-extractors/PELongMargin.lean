module

public import PEChangeConverseAttack

public section
noncomputable section

/-! # The effective occupancy at one or two more bits -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

open ListCase
variable {v : ListCase} {c n l m t : ℕ} {mode : Mode}

theorem Prepared.first_of_few (h : Prepared v c) (e : v.t ≤ v.cutoff) : v.first := by
  have b := h.eps_bound
  have k : 1 ≤ 1/(1-v.eps) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-v.eps)]
    linarith [v.eps_pos]
  have a : (v.t:ℝ) ≤ v.cutoff := by exact_mod_cast e
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a)
    (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) k)).trans (Nat.cast_nonneg _)

theorem Prepared.compensate (h : Prepared v c) {ρ : ℝ} (p : 1-v.eps ≤ ρ)
    (u : ρ ≤ 1) (e : v.first ∨ ρ = 1) :
    ρ^(v.cutoff+1) ≤ 2^v.slack*ρ^(v.t+1) := by
  have hρ : 0 < ρ := by linarith [h.eps_bound]
  have s : (1:ℝ) ≤ 2^v.slack := one_le_pow₀ (by norm_num)
  rcases e with a|rfl
  · by_cases g : v.t ≤ v.cutoff
    · exact (pow_le_pow_of_le_one hρ.le u (Nat.succ_le_succ g)).trans
        (le_mul_of_one_le_left (by positivity) s)
    have b : 0 < 1-v.eps := by linarith [h.eps_bound]
    have j : (1/(1-v.eps))^(v.t-v.cutoff) ≤ (2:ℝ)^v.slack := by
      rw [← Real.rpow_natCast (2:ℝ),← Real.logb_le_iff_le_rpow (by norm_num)
        (by positivity),Real.logb_pow,Nat.cast_sub (by omega)]
      exact a
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at j
    have w : 1 ≤ 2^v.slack*ρ^(v.t-v.cutoff) :=
      j.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le p _) (by positivity))
    convert mul_le_mul_of_nonneg_right w (pow_nonneg hρ.le (v.cutoff+1)) using 1
    · rw [one_mul]
    rw [mul_assoc,← pow_add,show v.t-v.cutoff+(v.cutoff+1)=v.t+1 by omega]
  · simpa using s

theorem Prepared.slack_power (h : Prepared v c) :
    2^v.effective*8 * 2^v.slack = ((2:ℝ)^v.b)^2 * (2^(v.m+1))^(v.t+1) := by
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_add,← pow_add,← pow_mul,← pow_mul,← pow_add,
    mul_comm v.b,mul_comm (v.m+1),add_comm (2*v.b),h.ranges.2.2.2]

theorem Prepared.label_scale (h : Prepared v c) {ρ : ℝ} (p : 1-v.eps ≤ ρ)
    (u : ρ ≤ 1) (j : ℕ) (e : v.first ∨ ρ = 1 ∨ 1 ≤ j) :
    2^v.effective / (2^(v.m+1+j)*ρ)^(v.t+1) ≤ (1/(8*v.eps^2))/ρ^(v.cutoff+1) := by
  have hρ : 0 < ρ := by linarith [h.eps_bound]
  have f : ρ^(v.cutoff+1) ≤ 2^v.slack * (2^j*ρ)^(v.t+1) := by
    by_cases z : 1 ≤ j
    · have r : (2:ℝ) ≤ 2^j := le_self_pow₀ (by norm_num) (by omega)
      have l : 1 ≤ 2^j*ρ :=
        (show 1 ≤ 2*ρ by linarith [h.eps_bound]).trans
          (mul_le_mul_of_nonneg_right r hρ.le)
      exact (pow_le_one₀ hρ.le u).trans (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ l))
    rw [show j = 0 by omega,pow_zero,one_mul]
    exact h.compensate p u (by tauto)
  rw [eps, pow_add 2 (v.m+1),mul_assoc,mul_pow (2^(v.m+1))]
  field_simp
  have w := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 2^v.effective*8 by positivity)
  rw [← mul_assoc,h.slack_power] at w
  linarith

end PolylogExtractors.JointChanges

end

/-! ## Poisson tails by pairing terms around the mode -/

section

open Classical

namespace PolylogExtractors

namespace Tail

open Real Finset Poisson

variable {a x y : ℝ} {j : ℕ}

private theorem reflect {i : ℕ} (hl : ↑j ≤ x) (hi : i < j) :
    pois x (j - 1 - i) ≤ pois x (j+i) := by
  have h : (0:ℝ) < j := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hx := h.trans_le hl
  induction i with
  | zero =>
    have he := mass_rec x (j-1)
    rw [Nat.sub_add_cancel (by omega), ← Nat.cast_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega)] at he
    rw [Nat.sub_zero, Nat.add_zero]
    apply le_of_mul_le_mul_left _ hx
    rw [← he]
    exact mul_le_mul_of_nonneg_right hl (mass_nonneg hx.le _)
  | succ i ih =>
    have hi' : i < j := by omega
    have he := mass_rec x (j-1-(i+1))
    rw [show j-1-(i+1)+1 = j-1-i by omega, ← Nat.cast_succ, Nat.succ_eq_add_one,
      show j-1-(i+1)+1 = j-1-i by omega] at he
    have hp := mass_rec x (j+i)
    have hu : (↑(j-1-i):ℝ) * (↑(j+i)+1) ≤ x^2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add]
      nlinarith [sq_nonneg ((i:ℝ)+1)]
    rw [← Nat.add_assoc]
    apply le_of_mul_le_mul_left _ (show 0 < x * (↑(j+i)+1) by positivity)
    calc
      _ = ↑(j-1-i) * (↑(j+i)+1) * pois x (j-1-i) := by
        rw [mul_right_comm, ← he]; ring
      _ ≤ x^2 * pois x (j+i) := mul_le_mul hu (ih hi') (mass_nonneg hx.le _) (sq_nonneg _)
      _ = _ := by rw [mul_assoc, hp]; ring

/-- Pair the probabilities at j−1−i and j+i. -/
theorem paired (hl : ↑j ≤ x) :
    (∑ i ∈ range j, pois x i) ≤ 1/2 := by
  have hx := (Nat.cast_nonneg _).trans hl
  have he : (∑ i ∈ range j, pois x i) ≤ ∑ i ∈ range j, pois x (j+i) := by
    conv_lhs => rw [← sum_range_reflect (pois x) j]
    apply sum_le_sum
    exact fun _ hi => reflect hl (mem_range.mp hi)
  have h := Sampling.sum_pois hx (j+j)
  rw [sum_range_add] at h
  linarith

/-- For positive mean, the central atom gives a lower bound at every threshold `a ≤ 1`. -/
theorem modal_lower (hx : 0 < x) (ha : a ≤ 1) :
    a * pois x ⌊x⌋₊ + (1-a)/2 ≤ excess a x := by
  have hp := paired (Nat.floor_le hx.le)
  refine le_trans ?_ (test_le hx ⌊x⌋₊ a)
  rw [test, cdf, sum_range_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp)]

private theorem endpoint {r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (h : 0 ≤ ((j:ℝ)+1/2-x)*(x-r)) :
    √r * pois r j ≤ √x * pois x j := by
  rw [← log_le_log_iff (mul_pos (by positivity) (mass_pos hr _))
      (mul_pos (by positivity) (mass_pos hx _)),
    log_mul (by positivity) (mass_pos hr _).ne',
    log_mul (by positivity) (mass_pos hx _).ne',
    log_sqrt hr.le, log_sqrt hx.le, log_mass hr, log_mass hx]
  have ht := log_le_sub_one_of_pos (div_pos hr hx)
  rw [log_div hr.ne' hx.ne', show r / x - 1 = (r-x) / x by rw [sub_div, div_self hx.ne'],
    le_div_iff₀ hx] at ht
  apply le_of_mul_le_mul_right _ hx
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (j:ℝ)+1/2 by positivity)]

private theorem integer_floor {n : ℕ} (hn : 8 ≤ n) :
    1.115 ≤ √8 * (loss n / √(n:ℝ)) := by
  have hm := central_le (m := 8) (by decide) hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity), at_floor (by norm_num),
    Nat.floor_ofNat, pois, exp_neg]
  have he : exp 8 = (exp 1)^8 := by
    simp
  rw [he]
  norm_num [Nat.factorial]
  have hu := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 8
  field_simp
  linarith

private theorem central_rep {n : ℕ} (hn : 0 < (n:ℝ)) :
    loss n / √(n:ℝ) = √(n:ℝ) * pois n n := by
  rw [at_floor hn.le, Nat.floor_natCast, div_eq_iff (by positivity)]
  nlinarith [congrArg (fun t => t * pois n n) (sq_sqrt hn.le)]

/-- The normalized mass on every interval from eight onwards clears a fixed margin. -/
theorem eight_mass (hx : 8 ≤ x) : 1.115 ≤ √8 * (√x * pois x ⌊x⌋₊) := by
  let j := ⌊x⌋₊
  have hj : 8 ≤ j := Nat.le_floor (by simpa using hx)
  have h0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp : 0 < x := by linarith
  rcases le_total x ((j:ℝ)+1/2) with h | h
  · have hr := integer_floor hj
    rw [central_rep h0] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left
      (endpoint hp h0 (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Nat.floor_le hp.le))))
      (by positivity))
  have hr := integer_floor (Nat.le_succ_of_le hj)
  rw [central_rep (by positivity), Nat.cast_succ] at hr
  have ht : √(j+1:ℝ) * pois (j+1:ℝ) (j+1) = √(j+1:ℝ) * pois (j+1:ℝ) j :=
    congrArg _ (mul_left_cancel₀ (by positivity) (mass_rec (j+1:ℝ) j))
  rw [ht] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (endpoint hp (by positivity) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Nat.lt_floor_add_one x).le))) (by positivity))

end Tail
end PolylogExtractors

end

/-! ## The uniform excess margin for three or more accuracy bits -/

section

open Classical

namespace PolylogExtractors

namespace Tail

open Real Finset Poisson

variable {a x y : ℝ} {j : ℕ}

private theorem quintic {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    101/100 < 1.115 * ((1-z/8)^5 * (1-z/15)) + z/2 := by
  let u := 1-z/8
  let r : ℝ := 29/32
  have hr : 0 < r := by unfold r; norm_num
  have hu : 0 ≤ u := by unfold u; linarith
  have he : (r^5 + 5*r^4*(u-r)) ≤ u^5 := by
    have ht := one_add_mul_le_pow (a := (u-r)/r)
      ((le_div_iff₀ hr).2 (by linarith)) 5
    rw [show 1 + (u-r)/r = u/r by field_simp; ring, div_pow] at ht
    have h := (le_div_iff₀ (by positivity)).mp ht
    convert h using 1
    norm_num
    field_simp
    ring
  have hl := mul_le_mul_of_nonneg_right he (show 0 ≤ 1-z/15 by linarith)
  change 101/100 < 1.115 * (u^5 * (1-z/15)) + z/2
  unfold r u at hl
  unfold u
  nlinarith [sq_nonneg (z - 3/4)]

private theorem factor (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : 1-z/8 ≤ a) (hb : 1-z/8 ≤ a^m) :
    101/100 < 1.115 * (a * √(a^(8*m+1))) + z/2 := by
  have hu : 0 ≤ 1-z/8 := by linarith
  have hp := hu.trans ha
  have hr : 1-z/15 ≤ √a := le_sqrt_of_sq_le (by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')])
  have hv : √(a^(8*m+1)) = (a^m)^4 * √a := by
    rw [pow_succ, Nat.mul_comm 8 m, pow_mul, sqrt_mul (by positivity)]
    congr 1
    rw [show (a^m)^8 = ((a^m)^4)^2 by rw [← pow_mul (a^m) 4 2],
      sqrt_sq (by positivity)]
  rw [hv]
  refine (quintic hz hz').trans_le ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [pow_succ, mul_comm _ (1-z/8), ← mul_assoc]
  exact mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ hu hb 4) (by positivity) hp) hr
    (by linarith) (by positivity)

private theorem scale_identity {e : ℝ} {d : ℕ} (he : 0 < e) (ha : 0 < a)
    (hm : x = (1/(8*e^2))/a^(d+1)) :
    √8 * √x * (e * √(a^(d+1))) = 1 := by
  have hx : 0 < x := by rw [hm]; positivity
  have h : (√8 * √x * (e * √(a^(d+1))))^2 = 1 := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt hx.le,
      sq_sqrt (by positivity), hm]
    field_simp
  nlinarith [show 0 < √8 * √x * (e * √(a^(d+1))) by positivity]

private theorem long (m : ℕ) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/8)
    (hm : (8:ℝ)*m*e = 1) (ha : 1-e ≤ a) (ha' : a ≤ 1)
    (hx : x = (1/(8*e^2))/a^(8*m+1)) : (101/100)*e < excess a x := by
  have hp : 0 < a := by linarith
  have hg : 8 ≤ x := by
    rw [hx]
    apply le_trans (b := 1/(8*e^2))
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le ha')
  let z := (1-a)/e
  have hz : 0 ≤ z := div_nonneg (by linarith) he.le
  have hz' : z ≤ 1 := (div_le_one he).2 (by linarith)
  have huz : e * z = 1-a := mul_div_cancel₀ _ he.ne'
  have h1 : 1-z/8 ≤ a := by nlinarith [mul_le_mul_of_nonneg_right he' hz]
  have h2 : 1-z/8 ≤ a^m := by
    have hb := one_add_mul_le_pow (show -2 ≤ a-1 by linarith) m
    rw [show 1+(a-1) = a by ring] at hb
    have hh : z = 8*m*(1-a) := by rw [← huz, ← mul_assoc, hm, one_mul]
    linarith
  have ht := mul_lt_mul_of_pos_right (factor m hz hz' h1 h2) he
  have hc := scale_identity he hp hx
  have hh : 1.115 * (a * √(a^(8*m+1))) * e ≤ a * pois x ⌊x⌋₊ := by
    apply le_of_mul_le_mul_left _ (show 0 < √8 * √x by
      have : 0 < x := by linarith
      positivity)
    calc
      _ = (√8 * √x * (e * √(a^(8*m+1)))) * (a * 1.115) := by ring
      _ ≤ _ := by rw [hc,one_mul]; linarith [mul_le_mul_of_nonneg_left (eight_mass hg) hp.le]
  refine lt_of_lt_of_le ?_ (modal_lower (show 0 < x by linarith) ha')
  linarith

/-- The exact power-of-two scaling avoids interpolation in the number of reports. -/
theorem many_bits {b : ℕ} (hb : 3 ≤ b) (ha : 1-1/(2:ℝ)^b ≤ a) (ha' : a ≤ 1)
    (hx : 0 < x) (hx' : x ≤ (1/(8*(1/(2:ℝ)^b)^2))/a^(2^b+1)) :
    (101/100)*(1/(2:ℝ)^b) < excess a x := by
  have hi : (8:ℝ) ≤ 2^b := by
    simpa only [show (2:ℝ)^3 = 8 by norm_num] using
      pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hb
  have he' := one_div_le_one_div_of_le (show (0:ℝ) < 8 by norm_num) hi
  let m : ℕ := 2^(b-3)
  have hm : 2^b = (8:ℕ)*m := by
    dsimp only [m]
    conv_lhs => rw [show b = 3+(b-3) by omega, pow_add]
    norm_num
  have h1 : (8:ℝ) * m * (1/2^b) = 1 := by
    have hv : (8:ℝ)*m = 2^b := by exact_mod_cast hm.symm
    rw [hv, mul_one_div, div_self (by positivity)]
  refine lt_of_lt_of_le ?_ (second_anti (show 0 < a by linarith) hx hx')
  apply long m (by positivity) he' h1 ha ha'
  rw [hm]

end Tail
end PolylogExtractors

end
