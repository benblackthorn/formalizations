module

public import PEBorderCost
import Mathlib.Data.Nat.Factorial.Cast

public section
noncomputable section

/-! # Parameters of the Poisson cell law -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson
variable {m H n i j R : ℕ} {x z a b t : ℝ} {w f g : ℕ → ℝ}

theorem exp_control (hz : 0 ≤ z) (ht : |t| ≤ 1) (hv : z*t^2 ≤ H) :
    exp (z*(exp t-1-t)) ≤ 4^H := by
  have hh : exp t - 1 - t ≤ t^2 := by
    have q := Real.exp_bound ht (by decide : 0 < 2)
    norm_num [sum_range_succ,Nat.factorial,sq_abs] at q
    linarith only [(abs_le.mp q).2,sq_nonneg t]
  apply (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hh hz).trans hv)).trans
  simpa only [mul_one] using (Real.exp_natCast_mul H 1).le.trans
    (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three] : exp 1 ≤ 4) H)

theorem infinite (hz : 0 ≤ z) : Law (pois z) z (loss z) := by
  have hn := mass_nonneg hz
  refine ⟨hn,hz,Majorant.Mean.law z,?_,?_,?_,?_,?_⟩
  · simpa [Majorant.Mean] using Majorant.Mean.falling z 1
  · exact Paid.of_sum (Majorant.Mean.deficit z) hn (fun _ => le_max_right _ _)
  · exact fun H => Paid.of_sum (Majorant.Mean.falling z H) hn (fun _ => by positivity)
  · exact Paid.of_sum (Majorant.square z) hn (fun _ => sq_nonneg _)
  intro t H ht hv
  exact (Paid.of_sum (Majorant.Mean.mgf z t) hn (fun _ => (exp_pos _).le)).weaken
    (exp_control hz ht hv)

theorem root_half (hz : 0 ≤ z) : loss z ≤ √z / 2 := by
  refine (single_bound hz).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_)
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity)]
  linarith [exp_one_gt_d9]

theorem peak (hz : 0 ≤ z) (j : ℕ) : z * pois z j ≤ loss z := by
  have e (k : ℕ) :
      ∑ i ∈ range (k+1), (z-i) * pois z i = z * pois z k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,Nat.cast_succ, ← mass_rec]; ring
  rw [← e]
  refine le_trans ?_ ((infinite hz).deficit (range (j+1)))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (mass_nonneg hz i)

theorem atoms (hz : 0 < z) (j : ℕ) : pois z j ≤ 1/√z := by
  have he := (peak hz.le j).trans (root_half hz.le)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < √z by positivity)
  rw [mul_assoc, ← sq, sq_sqrt hz.le]
  linarith only [he,sqrt_nonneg z]

end PolylogExtractors.Border

end

/-! ## Exact moment formulas, including both degenerate laws -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem bin_zero (hj : R < j) (p : ℝ) : bin R p j = 0 := by
  simp [bin,Nat.choose_eq_zero_of_lt hj]

theorem bin_nn (hp : 0 ≤ p) (hu : p ≤ 1) (R i : ℕ) : 0 ≤ bin R p i := by
  have ht := sub_nonneg.mpr hu
  unfold bin
  positivity

theorem compact (R : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    HasSum (fun i => f i * bin R p i) (∑ i ∈ range (R+1), f i * bin R p i) := by
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [mem_range,not_lt] at hi
  rw [bin_zero hi,mul_zero]

theorem total (R : ℕ) (p : ℝ) : HasSum (bin R p) 1 := by
  have hh := add_pow p (1-p) R
  rw [show p+(1-p) = 1 by ring, one_pow] at hh
  have e : (∑ i ∈ range (R+1), bin R p i) = 1 := by
    rw [hh]
    exact sum_congr rfl fun i _ => by unfold bin; ring
  rw [← e]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [mem_range,not_lt] at hi
  exact bin_zero hi p

theorem choose (R j : ℕ) (p : ℝ) :
    HasSum (fun i : ℕ => (i.choose j : ℝ) * bin R p i) ((R.choose j:ℝ)*p^j) := by
  rw [← hasSum_nat_add_iff' j]
  have hz : ∑ i ∈ range j, (i.choose j : ℝ) * bin R p i = 0 :=
    sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [hz, sub_zero]
  have h := (total (R-j) p).mul_left ((R.choose j:ℝ)*p^j)
  rw [mul_one] at h
  apply h.congr_fun
  intro i
  have he : (R.choose (i+j):ℝ) * (i+j).choose j = R.choose j * ((R-j).choose i:ℝ) := by
    exact_mod_cast (by rw [Nat.choose_mul (Nat.le_add_left j i), Nat.add_sub_cancel] :
      R.choose (i+j) * (i+j).choose j = R.choose j * (R-j).choose i)
  unfold bin
  rw [pow_add,show R-(i+j) = R-j-i by omega]
  linear_combination (p^j*p^i*(1-p)^(R-j-i)) * he

end PolylogExtractors.Border

end

/-! ## The generating function and variance of the binomial reference count -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem factorial (R j : ℕ) (p : ℝ) :
    HasSum (fun i : ℕ => (i.descFactorial j : ℝ) * bin R p i) ((R.descFactorial j:ℝ)*p^j) := by
  simpa only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc] using
    (choose R j p).mul_left (j.factorial:ℝ)

theorem first (R : ℕ) (p : ℝ) :
    HasSum (fun i : ℕ => (i:ℝ)*bin R p i) (R*p) := by
  simpa only [Nat.descFactorial_one,pow_one] using factorial R 1 p

theorem squared (R : ℕ) (p : ℝ) :
    HasSum (fun i : ℕ => ((i:ℝ)-R*p)^2*bin R p i) (R*p*(1-p)) := by
  have h := ((factorial R 2 p).add ((first R p).mul_left (1-2*R*p))).add
    ((total R p).mul_left ((R*p)^2))
  rw [Nat.cast_descFactorial_two,show (R:ℝ)*(R-1)*p^2+(1-2*R*p)*(R*p)+(R*p)^2*1 =
    R*p*(1-p) by ring] at h
  apply h.congr_fun
  intro i
  simp only [Nat.cast_descFactorial_two]
  ring

theorem generating (R : ℕ) (p t : ℝ) :
    HasSum (fun i : ℕ => exp (t*(i-R*p))*bin R p i)
      (exp (-(t*(R*p))) * (exp t*p + (1-p))^R) := by
  have h := compact R p (fun i => exp (t*(i-R*p)))
  suffices he : (∑ i ∈ range (R+1), exp (t*(i-R*p))*bin R p i) =
      exp (-(t*(R*p))) * (exp t*p + (1-p))^R by rwa [← he]
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [bin, mul_sub,sub_eq_add_neg,exp_add, mul_comm t (i:ℝ),exp_natCast_mul,mul_pow]
  ring

theorem mgf_limit (R : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    exp (-(t*(R*p))) * (exp t*p + (1-p))^R ≤ exp (R*p*(exp t-1-t)) := by
  have hn := sub_nonneg.mpr hu
  have hv : exp t*p + (1-p) ≤ exp (p*(exp t-1)) := by
    linarith [add_one_le_exp (p*(exp t-1))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv R)
    (exp_pos (-(t*(R*p)))).le).trans_eq ?_
  rw [← exp_natCast_mul, ← exp_add]
  congr 1
  ring

end PolylogExtractors.Border

end

/-! ## The binomial cost bounds with the same constants as for Poisson counts -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem finite (hR : 0 < R) (hp : 0 ≤ p) (hu : p ≤ 1) (he : (R:ℝ)*p = z) :
    Law (bin R p) z (binLoss R z) := by
  subst z
  have hn := bin_nn hp hu R
  have hz : 0 ≤ (R:ℝ)*p := by positivity
  refine ⟨hn,hz,total R p,first R p,?_,?_,?_,?_⟩
  · apply Paid.of_sum _ hn (fun _ => le_max_right _ _)
    rw [binLoss,mul_div_cancel_left₀ _ (by positivity : (R:ℝ) ≠ 0)]
    exact compact R p _
  · intro H
    have hs : (R.descFactorial H : ℝ) ≤ (R:ℝ)^H := by
      exact_mod_cast R.descFactorial_le_pow H
    refine (Paid.of_sum (factorial R H p) hn (fun _ => by positivity)).weaken ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · refine (Paid.of_sum (squared R p) hn (fun _ => sq_nonneg _)).weaken ?_
    exact mul_le_of_le_one_right hz (sub_le_self _ hp)
  intro t H ht hv
  exact (Paid.of_sum (generating R p t) hn (fun _ => (exp_pos _).le)).weaken
    ((mgf_limit R hp hu t).trans (exp_control hz ht hv))

theorem by_mean (hR : 0 < R) (hz : 0 ≤ z) (hu : z ≤ R) :
    Law (bin R (z/R)) z (binLoss R z) :=
  finite hR (by positivity) ((div_le_one (by positivity)).mpr hu) (by field_simp)

theorem symm (R : ℕ) (p : ℝ) (hi : i ≤ R) :
    bin R (1-p) (R-i) = bin R p i := by
  rw [bin,bin, Nat.choose_symm hi, Nat.sub_sub_self hi,sub_sub_cancel]
  ring

theorem reverse_sum {a : ℝ} (h : Paid (bin R (1-p)) f a) :
    (∑ i ∈ range (R+1), f (R-i) * bin R p i) ≤ a := by
  have e : (∑ i ∈ range (R+1), f (R-i) * bin R p i) =
      ∑ i ∈ range (R+1), f i * bin R (1-p) i := by
    rw [← sum_range_reflect (fun i => f i * bin R (1-p) i)]
    apply sum_congr rfl
    intro i hi
    rw [show R+1-1-i=R-i by omega,symm R p (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [e]
  exact h _

end PolylogExtractors.Border

end

/-! ## A local bound from the two complementary truncated means -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem reflection (hR : 0 < R) (hz : 0 ≤ z) (hu : z ≤ R) :
    binLoss R (R-z) = binLoss R z := by
  rw [Bin.product hR (sub_nonneg.mpr hu) (sub_le_self _ hz),sub_sub_cancel,
    Bin.product hR hz hu, mul_comm]

theorem initial (hR : 0 < R) (hz : 0 ≤ z) (hu : z ≤ R) (hi : i ≤ R) (hl : (i:ℝ) ≤ z) :
    (1-z/R)*z * bin R (z/R) i ≤ binLoss R z := by
  have he : (R:ℝ)*(z/R)=z := by field_simp
  have h := (by_mean hR hz hu).deficit (range (i+1))
  rw [Bin.telescope hi hl _ he] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((by_mean hR hz hu).nn i)) h
  rw [show (1-z/R)*z = (R-z)*(z/R) by field_simp]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) (by positivity)

theorem both (hR : 0 < R) (hz : 0 ≤ z) (hu : z ≤ R) (i : ℕ) :
    (1-z/R)*z * bin R (z/R) i ≤ binLoss R z := by
  by_cases hi : i ≤ R
  · rcases le_total (i:ℝ) z with hl|hl
    · exact initial hR hz hu hi hl
    have he : (↑(R-i) : ℝ) ≤ R-z := by rw [Nat.cast_sub hi]; linarith
    have h := initial hR (sub_nonneg.mpr hu) (sub_le_self _ hz) (Nat.sub_le _ _) he
    rw [reflection hR hz hu, show ((R:ℝ)-z)/R=1-z/R by
      rw [sub_div,div_self (by positivity : (R:ℝ) ≠ 0)],
      symm R _ hi, sub_sub_cancel] at h
    rwa [show (1-z/R)*z = z/R*(R-z) by field_simp]
  rw [bin_zero (lt_of_not_ge hi),mul_zero]
  simpa only [sum_empty] using (by_mean hR hz hu).deficit ∅

theorem bin_atoms (hR : 0 < R) (hz : 0 < z) (hu : 2*z ≤ R) (i : ℕ) :
    bin R (z/R) i ≤ 1/√z := by
  have hr : z ≤ R := by linarith
  have hh : 1/2 ≤ 1-z/R := by
    have ht : z/R ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hp := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hz.le)
    ((by_mean hR hz.le hr).nn i)).trans ((both hR hz.le hr i).trans
      ((Bin.compare_loss hR hz.le hr).2.trans (root_half hz.le)))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < √z by positivity)
  rw [mul_assoc, ← sq, sq_sqrt hz.le]
  linarith only [hp]

end PolylogExtractors.Border

end

/-! ## A discrete bound for the Cauchy kernel at every lattice shift -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

private def F (x : ℝ) := x/(1+|x|)

private theorem span (x : ℝ) : |F x| ≤ 1 := by
  rw [F,abs_div,abs_of_pos (by positivity : 0<1+|x|),div_le_iff₀ (by positivity)]
  linarith

private theorem step (x : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
    1/(1+x^2) ≤ (4/t)*(F (x+t)-F x) := by
  have h : t / ((1+|x+t|)*(1+|x|)) ≤ F (x+t)-F x := by
    rw [F,F,div_sub_div _ _ (by positivity) (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases le_total 0 x with hv|hv
    · rw [abs_of_nonneg hv,abs_of_nonneg (add_nonneg hv ht.le)]; linarith
    rw [abs_of_nonpos hv]
    rcases le_total 0 (x+t) with hq|hq
    · rw [abs_of_nonneg hq]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hv hq]
    rw [abs_of_nonpos hq]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/t))
  rw [← mul_div_assoc,div_mul_cancel₀ _ ht.ne']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := abs_add_le x t
  rw [abs_of_pos ht] at h₁
  nlinarith [sq_abs x,sq_nonneg (|x|-1),mul_le_mul_of_nonneg_right
    (by linarith : 1+|x+t| ≤ 2+|x|) (by positivity : 0 ≤ 1+|x|)]

theorem discrete (z : ℝ) (ht : 0 < t) (hu : t ≤ 1) (s : Finset ℕ) :
    ∑ i ∈ s, 1/(1+(t*(i-z))^2) ≤ 8/t := by
  let a := fun i : ℕ => F (t*(i-z))
  let N := s.sup id + 1
  have hs : s ⊆ range N := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  have h : ∀ i : ℕ, 1/(1+(t*(i-z))^2) ≤ 4/t*(a (i+1) - a i) := by
    intro i
    unfold a
    rw [Nat.cast_succ,show t*(i+1-z)=t*(i-z)+t by ring]
    exact step _ ht hu
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← mul_sum, sum_range_sub]
  have h₁ : a N ≤ 1 := (abs_le.mp (span _)).2
  have h₂ : -1 ≤ a 0 := (abs_le.mp (span _)).1
  field_simp
  linarith

end PolylogExtractors.Border

end

/-! ## The tails of the polynomial are paid for by exponential moments -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

/-- Use the smaller mean for finite counts, before undoing any reflection. -/
@[expose] def width (H : ℕ) (z : ℝ) := 192*√(H:ℝ)*√z
/-- Exponential moment parameter for controlling both tails of the polynomial at mean `z`. -/
@[expose] def rate (H : ℕ) (z : ℝ) := √(H:ℝ)/(4*√z)

theorem parameter (h : 1 ≤ H) (hz : (H:ℝ)/8 ≤ z) :
    0 < z ∧ H ≤ width H z ∧ 0 < rate H z ∧ rate H z ≤ 1 ∧
    z*(rate H z)^2 ≤ H := by
  have hh : (0:ℝ) < H := by positivity
  have hp : 0 < z := by linarith
  have hs : √(H:ℝ) ≤ 4*√z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hh.le,mul_pow,sq_sqrt hp.le]; linarith
  unfold width rate
  refine ⟨hp,?_,by positivity,(div_le_one (by positivity)).mpr hs,?_⟩
  · nlinarith [sq_sqrt hh.le, mul_le_mul_of_nonneg_left hs (sqrt_nonneg (H:ℝ)),
      mul_nonneg (sqrt_nonneg (H:ℝ)) (sqrt_nonneg z)]
  rw [div_pow,mul_pow,sq_sqrt hh.le,sq_sqrt hp.le]
  field_simp
  linarith

theorem tail_power (h : 1 ≤ H) (hz : 0 < z) (x : ℝ) :
    (3*|x/width H z|)^H ≤
      (1/(16:ℝ)^H)*(exp (rate H z*x)+exp (-rate H z*x)) := by
  have hp : 0 < rate H z := by unfold rate; positivity
  have he : 3*|x/width H z| = |rate H z*x| / (16*H) := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by unfold width; positivity : 0 < width H z)]
    unfold width rate
    field_simp
    rw [sq_sqrt (by positivity)]; ring
  rw [he,div_pow,mul_pow (16:ℝ),one_div,mul_comm ((16:ℝ)^H) ((H:ℝ)^H),← div_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le_pow H : (H.factorial:ℝ) ≤ (H:ℝ)^H)).trans ?_
  refine (pow_div_factorial_le_exp _ (abs_nonneg _) _).trans ?_
  rcases abs_choice (rate H z*x) with he|he
  · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
  rw [he,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

end PolylogExtractors.Border

end
