module

public import PEExpandedOccupancy

public section
noncomputable section

/-! # Baseline excess and integral block size for the converse -/

section

namespace PolylogExtractors.Tail

open Real Finset Poisson

/-- At an integer mean, the test just below the mean retains the central
    mass and charges at most half of the deficit. -/
private theorem integer_baseline {B : ℕ} {θ ε : ℝ} (hB : 8 ≤ B) (he : 0 < ε)
    (h : 1/(8*ε^2) = B) (lo : 1-ε ≤ θ) (hi : θ ≤ 1) :
    (1-θ) + 3/5*ε ≤ excess θ (1/(8*ε^2)) := by
  have hp : 0 < (B:ℝ) := by rw [← h]; positivity
  have hs : √8 * √(B:ℝ) = 1/ε := by
    rw [← sqrt_mul (by norm_num), ← h, show 8 * (1/(8*ε^2)) = (1/ε)^2 by field_simp,
      sqrt_sq (by positivity)]
  have hm := eight_mass (show (8:ℝ) ≤ B by exact_mod_cast hB)
  rw [Nat.floor_natCast, ← mul_assoc, hs, one_div, inv_mul_eq_div, le_div_iff₀ he] at hm
  have hj : B-1+1 = B := by omega
  have heq : pois B (B-1) = pois B B := by
    apply mul_left_cancel₀ hp.ne'
    rw [← mass_rec, ← Nat.cast_succ, Nat.succ_eq_add_one, hj]
  rw [h]
  refine le_trans ?_ (test_le hp (B-1) θ)
  rw [test, cdf, hj, heq]
  have hc := paired (j := B) (x := B) le_rfl
  linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hi)]

/-- The baseline mean gives an extra three fifths of the requested error. -/
theorem baseline (b : ℕ) (hb : 1 ≤ b) (θ : ℝ) (lo : 1-1/(2:ℝ)^b ≤ θ) (hi : θ ≤ 1) :
    let ε : ℝ := 1/(2:ℝ)^b
    (1-θ) + 3/5*ε ≤ excess θ (1/(8*ε^2)) := by
  by_cases h1 : b = 1
  · subst b
    norm_num at lo ⊢
    refine le_trans ?_ (test_le (by norm_num) 0 θ)
    have h : 3/5 ≤ exp (-(1/2)) :=
      le_trans (by norm_num) (rational_exp (by norm_num) (by norm_num))
    norm_num [test, cdf, pois]
    nlinarith
  by_cases h2 : b = 2
  · subst b
    norm_num at lo ⊢
    refine le_trans ?_ (test_le (by norm_num) 1 θ)
    have h : 1/8 ≤ exp (-2) :=
      le_trans (by norm_num) (rational_exp (by norm_num) (by norm_num))
    norm_num [test, cdf, sum_range_succ, pois]
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ b by omega)
  refine integer_baseline (B := 8*(2^k)^2) (Nat.le_mul_of_pos_right _ (by positivity))
    (by positivity) ?_ lo hi
  push_cast
  rw [pow_add]
  field_simp
  ring

/-- The factor M(M^t−1) absorbs the half-integer mean at one bit. -/
theorem block_integral (b M t : ℕ) (hb : 1 ≤ b) (tpos : 1 ≤ t) (hm : 2 ≤ M) :
    let ε : ℝ := 1/(2:ℝ)^b
    ∃ w : ℕ, (w:ℝ) = (1/(8*ε^2))*M*((M:ℝ)^t-1) := by
  have h : 1 ≤ M^t := Nat.one_le_pow t M (by omega)
  have he : Even (M*(M^t-1)) := by
    simpa [Nat.even_mul, Nat.even_sub h, Nat.even_pow, Nat.ne_of_gt tpos] using Nat.even_or_odd M
  obtain ⟨w, hw⟩ := he
  have hw' := congrArg (Nat.cast : ℕ → ℝ) hw
  push_cast [Nat.cast_sub h] at hw'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨(2^k)^2 * w, ?_⟩
  rw [mul_assoc, hw', pow_add]
  push_cast
  field_simp
  ring

end PolylogExtractors.Tail

end

/-! ## The minimizer and the cost of the reserved list -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

open ListCase
variable {v : ListCase} {c n l m t : ℕ} {mode : Mode}

/-- Bernoulli's inequality at the minimizer, including the zero-slack boundary. -/
theorem Prepared.minimum (h : Prepared v c) (x : ℝ) (hx : 1-v.eps ≤ x) :
    v.preferred^(v.t+1) * (x-(1-v.eps)) ≤ x^(v.t+1) * v.increment := by
  have hp : 0 < v.preferred := by linarith [h.preferred_half]
  have he : v.preferred = v.increment*(v.t+1) := by
    rw [mul_add,h.increment_mul,mul_one,preferred]
  have a : -2 ≤ x/v.preferred - 1 := by
    have p : 0 ≤ x := by linarith [h.eps_bound]
    linarith [div_nonneg p hp.le]
  have d := one_add_mul_le_pow a (v.t+1)
  rw [add_sub_cancel,div_pow] at d
  have r := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (pow_pos hp _)).mp d) h.increment_pos.le
  push_cast at r
  have m : v.increment * (1+((v.t:ℝ)+1)*(x/v.preferred-1)) = x-(1-v.eps) := by
    rw [mul_add,mul_one,← mul_assoc,← he,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]
    unfold preferred
    ring
  rw [← m]
  linarith only [r]

/-- The marker loss is measured per point of the assigned subset. -/
theorem Prepared.overflow_loss (h : Prepared v c) {M : ℝ}
    (mp : 2^v.m ≤ M) (hm : 2 ≤ M) :
    let B := 1/(8*v.eps^2)
    let J := M^v.t
    1/J ≤ 1/100 ∧
      1/(J-1)/2 + Real.sqrt (1/(B*M))/2 + v.t/(B*M*(J-1)) ≤ v.eps/100 := by
  intro B J
  have he := v.eps_pos
  have ht : 1 ≤ (v.t:ℝ) := by exact_mod_cast h.changes
  have hM : 0 < M := by linarith only [hm]
  have mJ : M ≤ J := le_self_pow₀ (by linarith only [hm]) (Nat.ne_of_gt h.changes)
  have hj : 1 ≤ J-1 := by linarith only [hm,mJ]
  have hJ : 0 < J-1 := zero_lt_one.trans_le hj
  have hB : 1/2 ≤ B := by
    refine (le_div_iff₀ (by positivity)).mpr ?_
    nlinarith only [mul_self_le_mul_self he.le h.eps_bound]
  have hb : 0 < B := by linarith only [hB]
  have deep : 2*(v.t/M) ≤ v.eps^2/10000 := by
    have a := (div_le_div_of_nonneg_left (Nat.cast_nonneg v.t) (by positivity) mp).trans h.deep
    have d : 0 ≤ (basis v c).δ := (Plan.precision _).le
    have f := mul_nonneg d (Nat.cast_nonneg (α := ℝ) v.t)
    have j : (basis v c).δ * ((v.t:ℝ)+1) * 10^30 ≤ v.eps^2 := h.roundoff
    linarith only [a,d,f,j]
  have tiny : 2/M ≤ v.eps^2/10000 := by
    refine le_trans ?_ deep
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [ht]) hM.le
  have a : 1/(J-1) ≤ 2/M := by
    rw [div_le_div_iff₀ hJ hM]
    linarith only [mJ,hm]
  have b : 1/(B*M) ≤ 2/M := by
    rw [div_le_div_iff₀ (by positivity) hM]
    linarith only [mul_le_mul_of_nonneg_right hB hM.le]
  have s : Real.sqrt (1/(B*M)) ≤ v.eps/100 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow, show (100:ℝ)^2 = 10000 by norm_num]
    exact b.trans tiny
  have c : v.t/(B*M*(J-1)) ≤ 2*(v.t/M) := by
    calc
      _ ≤ v.t/(B*M) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (le_mul_of_one_le_right (by positivity) hj)
      _ = v.t * (1/(B*M)) := (mul_one_div _ _).symm
      _ ≤ v.t * (2/M) := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
      _ = _ := by ring
  have e : v.eps^2 ≤ v.eps := by
    simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left v.eps_le_one he.le
  constructor
  · refine (one_div_le_one_div_of_le hJ (sub_le_self J zero_le_one)).trans ?_
    linarith only [a,tiny,e,v.eps_le_one]
  · linarith only [a,tiny,e,s,c,deep,he]

/-- The slack converts the column size to the mass before reserving a list. -/
theorem Prepared.overflow_scale (h : Prepared v c) (M : ℝ) :
    let θ := M/2^(v.m+1)
    let B := 1/(8*v.eps^2)
    B*M*M^v.t/2^v.effective = 2^v.slack * θ^(v.t+1) := by
  intro θ B
  unfold θ B eps
  rw [mul_assoc, ← pow_succ', div_pow M]
  field_simp
  rw [mul_right_comm, ← h.slack_power]
  ring

/-- Compare the cost at the actual column share with the minimum. -/
theorem Prepared.blocked_bound (h : Prepared v c) (q : v.blocked)
    {θ : ℝ} (lo : 1-v.eps ≤ θ) :
    7/4 * (θ-(1-v.eps)) ≤ v.eps * (2^v.slack * θ^(v.t+1)) := by
  apply le_of_mul_le_mul_right _ h.increment_pos
  have a : 7/4 * v.increment ≤ v.eps * 2^v.slack * v.preferred^(v.t+1) :=
    (le_div_iff₀ h.increment_pos).mp q.2
  have l := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr lo)
  have r := mul_le_mul_of_nonneg_left (h.minimum θ lo)
    (mul_nonneg v.eps_pos.le (by positivity : (0:ℝ) ≤ 2^v.slack))
  linarith only [l,r]

end PolylogExtractors.JointChanges

end

/-! ## Failure with one more bit at the larger ratio -/

section

namespace PolylogExtractors.Expanded
open Classical Finset ListCase

open JointChanges (Prepared)
variable {v : ListCase} {c n l m t : ℕ} {mode : Mode}

variable {mode : Mode} {F : Word v.n × Word v.n → Word (v.m+1)}

/-- Once the baseline block fits, its excess forces a larger column share. -/
private theorem Protected.overflow_gain (h : Prepared v c) (b : Protected v mode F)
    (reserved : ReservedRows) :
    let M : ℝ := letters mode F
    let θ := M/2^(v.m+1)
    let B := 1/(8*v.eps^2)
    2^v.m ≤ M → 1-v.eps ≤ θ → θ ≤ 1 → B*M^(v.t+1) ≤ 2^v.effective →
      58/100 * (v.eps * (2^v.slack * θ^(v.t+1))) ≤ θ-(1-v.eps) := by
  intro M θ B mp lo hi fit
  let J := M^v.t
  let p := B*M*(J-1)/2^v.effective
  let x := 2^v.slack * θ^(v.t+1)
  have he := v.eps_pos
  have hb : 0 < B := by unfold B; positivity
  have hm : 2 ≤ M :=
    (le_self_pow₀ (by norm_num) (by have : 1000 ≤ v.m := h.sizes.2.2.2; omega : v.m ≠ 0)).trans mp
  have hM : 0 < M := by linarith only [hm]
  have hj : 0 < J-1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith only [hm]) (Nat.ne_of_gt h.changes))
  have hJ : 0 < J := pow_pos hM _
  have hx : 0 < x := by unfold x θ; positivity
  obtain ⟨few,loss⟩ := h.overflow_loss mp hm
  have scale : B*M*J/2^v.effective = x := h.overflow_scale M
  have hp : 99/100*x ≤ p := by
    calc
      _ ≤ (1-1/J)*x := mul_le_mul_of_nonneg_right (by linarith only [few]) hx.le
      _ = p := by
        rw [← scale]
        unfold p
        field_simp
  have marker : v.t/(2:ℝ)^v.n ≤ p * (v.t/(B*M*(J-1))) := by
    refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show v.effective ≤ v.n from (Nat.sub_le _ _).trans h.cap))) ?_
    unfold p
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (by positivity)]
  have base : 1-θ + 3/5*v.eps ≤ excess θ B := Tail.baseline v.b h.accuracy θ lo hi
  have gain : 59/100*v.eps + v.t/(B*M*(J-1)) ≤
      excess θ B - (1-θ) - 1/(J-1)/2 - Real.sqrt (1/(B*M))/2 := by
    linarith only [base,loss]
  have two : 2 ≤ letters mode F := by unfold M at hm; exact_mod_cast hm
  have upper := b.reserved_bound h reserved two fit
  change 1-θ + p*(excess θ B - (1-θ) - 1/(J-1)/2 - Real.sqrt (1/(B*M))/2) -
    v.t/(2:ℝ)^v.n ≤ v.eps at upper
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  have g₁ := mul_le_mul_of_nonneg_left gain hp₀
  have g₂ := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 59/100*v.eps)
  change 58/100 * (v.eps*x) ≤ θ-(1-v.eps)
  linarith only [upper,marker,g₁,g₂,mul_pos he hx]

/-- The blocked regime rules out a robust map with one more bit than the base length. -/
theorem Protected.blocked_contra (h : Prepared v c) (b : Protected v mode F) (labels : RandomRows)
    (reserved : ReservedRows) (q : v.blocked) : False := by
  let M : ℝ := letters mode F
  let θ := M/2^(v.m+1)
  let B := 1/(8*v.eps^2)
  obtain ⟨lo,hi,mp⟩ := b.column_bounds h le_rfl
  have hM : 0 < M := lt_of_lt_of_le (by positivity) mp
  have pos : 0 < θ := by unfold θ; positivity
  have he := v.eps_pos
  have lower := b.mean_lower h labels (Nat.le_succ _) lo hi mp
  have fit : B*M^(v.t+1) ≤ 2^v.effective := by
    apply (le_div_iff₀ (by positivity)).mp
    exact le_trans (le_div_self (by unfold B; positivity) (by positivity)
      (pow_le_one₀ pos.le hi)) lower.le
  have gain := b.overflow_gain h reserved mp lo hi fit
  have bound := h.blocked_bound q lo
  have strict : 0 < v.eps * (2^v.slack * θ^(v.t+1)) := by positivity
  linarith only [gain,bound,strict]

end PolylogExtractors.Expanded

end
