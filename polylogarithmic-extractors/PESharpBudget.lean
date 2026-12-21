module

public import PEShortfallProfile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Cast

public section
noncomputable section

/-! # Exponential correction from the central binomial mass -/

section

open Classical

namespace PolylogExtractors

namespace Sampling

open Real Finset Poisson

variable {N R s i j : ℕ}

private theorem log_trapezoid {x : ℝ} (hx : 1 ≤ x) : 2 * log x ≤ x - x⁻¹ := by
  let f := fun u : ℝ => u - u⁻¹ - 2 * log u
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt f (1 - -1 / u^2 - 2 * u⁻¹) u :=
    ((hasDerivAt_id' u).fun_sub ((hasDerivAt_id' u).fun_inv hu.ne')).fun_sub
      ((Real.hasDerivAt_log hu.ne').const_mul 2)
  have hm : MonotoneOn f (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hd t ht').deriv]
    field_simp
    nlinarith [sq_nonneg (t-1)]
  have h := hm (show (1:ℝ) ∈ Set.Ioi 0 from one_pos)
    (show x ∈ Set.Ioi 0 from zero_lt_one.trans_le hx) hx
  simpa [f, sub_nonneg] using h

/-- Logarithmic remainder after subtracting the leading two terms of the factorial estimate. -/
private def remainder (n : ℕ) := log n.factorial - n * log n + n

private theorem rem_step (n : ℕ) (hn : 0 < n) :
    1 / (2*((n:ℝ)+1)) ≤ remainder (n+1) - remainder n := by
  have hn' : (0:ℝ) < n := by positivity
  have h := log_trapezoid (x := (n+1:ℝ)/n) ((one_le_div hn').2 (by linarith))
  rw [log_div (by positivity) hn'.ne', inv_div] at h
  simp only [remainder, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [log_mul (by positivity) (by positivity)]
  have he : 1 / (2*((n:ℝ)+1)) =
      1 - n / (2:ℝ) * (((n:ℝ)+1)/n - (n:ℝ)/(n+1:ℝ)) := by field_simp; ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h hn'.le]

private theorem rem_growth {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ((n:ℝ)-m)/(2*n) ≤ remainder n - remainder m := by
  suffices ∀ k ≤ n, m ≤ k → ((k:ℝ)-m)/(2*n) ≤ remainder k - remainder m from this n le_rfl hmn
  intro k hk hmk
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have h0 := hm.trans_le hmk
    have hu : 1 / (2*(n:ℝ)) ≤ 1 / (2*((k:ℝ)+1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
      linarith
    rw [Nat.cast_succ, add_sub_right_comm, add_div]
    linarith [rem_step k h0, ih (by omega)]

/-- A comparison between a binomial mass at its own mean and the Poisson
    mass there. Only the success fraction enters the exponential gain. -/
theorem binomial_gain {l : ℕ} (hl : 0 < l) (hR : l < R) :
    exp (((l:ℝ)/R)/2) * pois l l ≤ bin R ((l:ℝ)/R) l := by
  have hR0 := hl.trans hR
  have hl' : (0:ℝ) < l := by positivity
  have hR' : (l:ℝ) < R := by exact_mod_cast hR
  have hf : 0 < (l:ℝ)/R := by positivity
  have hf' : (l:ℝ)/R < 1 := (div_lt_one (by positivity)).mpr hR'
  have hsub : 0 < R-l := Nat.sub_pos_of_lt hR
  have hh : 0 < 1-(l:ℝ)/R := sub_pos.mpr hf'
  rw [← log_le_log_iff (mul_pos (exp_pos _) (mass_pos hl' _)) (bin_pos hf hf' hR.le),
    log_mul (exp_pos _).ne' (mass_pos hl' _).ne', log_exp, log_mass hl', bin]
  have hc := Nat.choose_pos hR.le
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_choose ℝ hR.le, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    show 1-(l:ℝ)/R = ↑(R-l)/(R:ℝ) by rw [Nat.cast_sub hR.le, sub_div, div_self (by positivity)],
    log_div (by positivity) (by positivity)]
  have h := rem_growth hsub (Nat.sub_le R l)
  unfold remainder at h
  rw [show (R:ℝ)-↑(R-l) = l by rw [Nat.cast_sub hR.le]; ring,
    show (l:ℝ)/(2*R) = l/(R:ℝ)/2 by ring] at h
  rw [Nat.cast_sub hR.le] at h ⊢
  linarith

end Sampling
end PolylogExtractors

end

/-! ## Three lower bounds for the normalized central Poisson deficit -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson

variable {n : ℕ}

theorem root_one (h : 1 ≤ n) : 0.367 ≤ loss n / √(n:ℝ) := by
  refine le_trans ?_ (central_min h)
  rw [le_div_iff₀ (exp_pos _)]
  linarith only [exp_one_lt_d9]

theorem root_two (h : 2 ≤ n) : 0.382 ≤ loss n / √(n:ℝ) := by
  refine le_trans ?_ (central_le (by decide : 1 ≤ 2) h)
  rw [at_floor (Nat.cast_nonneg _),Nat.floor_natCast,pois]
  norm_num [Nat.factorial]
  rw [exp_neg,show exp 2 = exp 1 ^ 2 by simp]
  have upper : √2 ≤ 1.415 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have e := mul_le_mul upper (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2)
    (by positivity) (by norm_num)
  field_simp
  linarith only [e]

theorem root_four (h : 4 ≤ n) : 0.390 ≤ loss n / √(n:ℝ) := by
  refine le_trans ?_ (central_le (by decide : 1 ≤ 4) h)
  rw [at_floor (Nat.cast_nonneg _),Nat.floor_natCast,pois]
  norm_num [Nat.factorial]
  rw [exp_neg,show exp 4 = exp 1 ^ 4 by simp,
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
  have e := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4
  field_simp
  linarith only [e]

theorem quarter_exp : 1.284 ≤ exp (1/4) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (exp_pos (1/4)).le
  rw [← exp_natCast_mul]
  norm_num
  linarith only [exp_one_gt_d9]

end PolylogExtractors.Shortfall

end

/-! ## The cases with one or two bits of deficit -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson
variable {u q s : ℕ}

theorem dyadic_fit (h : u ≤ q) (s : ℕ) :
    ((2^u:ℕ):ℝ) * 2^s ≤ ((2^(q+s):ℕ):ℝ) := by
  push_cast
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem cap_one (h : u ≤ 1) :
    phi (2^(1+s)) (2^u) ((2:ℝ)^s) * √((2:ℝ)^s) ≤ 0.3535 := by
  have w : 2 ≤ (2:ℕ)^(1+s) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_right 1 s)
  refine threshold (by positivity) (by positivity) (by positivity) (dyadic_fit h s) ?_
    peak_zero peak_zero (by norm_num) (root_two w) ?_
  · exact fun x a b _ _ => by simpa using And.intro a (sub_nonneg.mpr b)
  push_cast
  rw [pow_add,pow_one]
  linarith only [show (0:ℝ) < 2^s by positivity]

theorem cap_two (h : u ≤ 2) (t : 2 ≤ s) :
    phi (2^(2+s)) (2^u) ((2:ℝ)^s) * √((2:ℝ)^s) ≤ 0.3535 := by
  have w : 16 ≤ (2:ℕ)^(2+s) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 4 ≤ 2+s by omega)
  have a : (4:ℝ) ≤ 2^s := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) t
  refine threshold (by positivity) (by positivity) (by positivity) (dyadic_fit h s) ?_
    peak_three peak_eleven (by norm_num) (root_sixteen w) ?_
  · intro x _ _ l r
    push_cast
    rw [pow_add]
    constructor <;> linarith
  push_cast
  rw [pow_add]
  linarith only [a]

end PolylogExtractors.Shortfall

end

/-! ## Exact evaluation with one observed class -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real

theorem one_class {a : ℝ} (ha : 0 ≤ a) (R : ℕ) :
    phi R 1 a = binLoss R a / a := by
  obtain ⟨z,w,e⟩ := Bin.attain R 1 ha
  have h : z 0 = a := by simpa using w.1.2
  simp [e,binObjective,h]

theorem four_small :
    phi (2^(2+0)) (2^0) ((2:ℝ)^0) * √((2:ℝ)^0) ≤ 0.3535 := by
  change phi 4 1 ((2:ℝ)^0) * √((2:ℝ)^0) ≤ _
  rw [pow_zero,one_class (by norm_num),
    Bin.shortfall (j := 1) (by decide) (by decide) (by norm_num) (by norm_num)]
  norm_num [Sampling.bin,Nat.choose]

theorem eight_small :
    phi (2^(3+0)) (2^0) ((2:ℝ)^0) * √((2:ℝ)^0) ≤ 0.3535 := by
  change phi 8 1 ((2:ℝ)^0) * √((2:ℝ)^0) ≤ _
  rw [pow_zero,one_class (by norm_num),
    Bin.shortfall (j := 1) (by decide) (by decide) (by norm_num) (by norm_num)]
  norm_num [Sampling.bin,Nat.choose]

theorem eight_double :
    phi (2^(2+1)) (2^0) ((2:ℝ)^1) * √((2:ℝ)^1) ≤ 0.3535 := by
  change phi 8 1 ((2:ℝ)^1) * √((2:ℝ)^1) ≤ _
  rw [pow_one,one_class (by norm_num),
    Bin.shortfall (j := 2) (by decide) (by decide) (by norm_num) (by norm_num)]
  have b : √2 ≤ 1.415 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Sampling.bin,Nat.choose]
  linarith only [b]

end PolylogExtractors.Shortfall

end

/-! ## Uniform positive margin for the one-bit gain -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real

theorem bonus_upper {q u s : ℕ} (h : u ≤ q)
    (c : q = 1 ∨ q = 2 ∧ (u = 0 ∨ 2 ≤ s) ∨ q = 3 ∧ u = 0 ∧ s = 0) :
    phi (2^(q+s)) (2^u) ((2:ℝ)^s) * √((2:ℝ)^s) ≤ 0.3535 := by
  rcases c with rfl | ⟨rfl,t⟩ | ⟨rfl,rfl,rfl⟩
  · exact cap_one h
  · by_cases e : 2 ≤ s
    · exact cap_two h e
    obtain rfl := t.resolve_right e
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
    · exact four_small
    exact eight_double
  exact eight_small

end PolylogExtractors.Shortfall

end

/-! ## A fixed approximation margin separates adjacent output lengths -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Real JointCells Highest
variable {A C B : ℕ} {m : Mode} {p : Goal}

@[expose] def precision : ℕ := 2^38

theorem ordinary_margin {q u s : ℕ} (h : u ≤ q) :
    phi (2^(q+s)) (2^u) ((2:ℝ)^s) * √((2:ℝ)^s) ≤ 0.45 := by
  have hx : 0 < (2:ℝ)^s := by positivity
  have hJ : 0 < (2:ℕ)^u := by positivity
  have hr : ((2^u:ℕ):ℝ)*(2:ℝ)^s ≤ ((2^(q+s):ℕ):ℝ) := by
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) hx.le
  refine (mul_le_mul_of_nonneg_right
    (((Bin.sandwich hJ hx hr).2).trans (Poisson.psi_bound hJ hx)) (sqrt_nonneg _)).trans ?_
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt hx.le,mul_pow,sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (5:ℝ)/2 ≤ exp 1 by linarith [exp_one_gt_d9]) hx.le,hx]

theorem fixed_fee {x : ℝ} (hx : 0 < x) :
    fee false precision x * √x ≤ 0.00001 := by
  have ht : 0 < √x := sqrt_pos.mpr hx
  simp only [fee,precision,Bool.false_eq_true,↓reduceIte]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [ht]

end PolylogExtractors.Maximum

end

/-! ## Discreteness of the length table from the two strict margins -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Real JointCells Highest
variable {A C B : ℕ} {m : Mode} {p : Goal}

@[expose] def Eligible (p : Goal) (m : Mode) (s : ℕ) : Prop :=
  p.r = s ∨ p.r = s+1 ∧ (p.lack m = 1 ∨ p.lack m = 2 ∧ (p.u = 0 ∨ 2 ≤ s) ∨
    p.lack m = 3 ∧ p.u = 0 ∧ s = 0)

@[expose] def Goal.cell (p : Goal) (s : ℕ) : CellCase := ⟨p.toContext,s,precision⟩

theorem threshold_sq {ε : ℝ} {r s : ℕ} (e : (2:ℝ)^(r+2)*ε^2 = 1)
    (h : r = s ∨ r = s+1) :
    (ε * √((2:ℝ)^s))^2 = if r = s then 1/4 else 1/8 := by
  rw [mul_pow,sq_sqrt (by positivity)]
  rcases h with rfl|rfl
  · rw [pow_add] at e
    simp only [↓reduceIte]
    linarith only [e]
  rw [pow_add,pow_succ] at e
  simp only [Nat.succ_ne_self,↓reduceIte]
  linarith only [e]

theorem rounding {s : ℕ} {ε : ℝ} (t : Eligible p m s)
    (hε : 0 ≤ ε) (e : (2:ℝ)^(p.r+2)*ε^2 = 1) :
    Profile (p.cell s) m + fee false precision ((2:ℝ)^s) ≤ ε := by
  have hq : p.u ≤ p.lack m := Nat.le_add_left _ _
  have hx : 0 < (2:ℝ)^s := by positivity
  have hh := threshold_sq e (t.imp_right And.left)
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hx)
  rw [add_mul]
  have hf := fixed_fee hx
  have ht : 0 ≤ ε * √((2:ℝ)^s) := by positivity
  change phi (2^(p.lack m+s)) (2^p.u) ((2:ℝ)^s) * _ + _ ≤ _
  rcases t with h|⟨h,hs⟩
  · rw [ite_eq_left h] at hh
    have hz : 0.49 ≤ ε * √((2:ℝ)^s) :=
      le_of_sq_le_sq (by rw [hh];norm_num) ht
    linarith only [hz,hf,ordinary_margin (s:=s) hq]
  rw [ite_eq_right (by omega : p.r ≠ s)] at hh
  have hz : 0.35352 ≤ ε * √((2:ℝ)^s) :=
    le_of_sq_le_sq (by rw [hh];norm_num) ht
  linarith only [hz,hf,Shortfall.bonus_upper hq hs]

end PolylogExtractors.Maximum

end

/-! ## Charging fixed moment accuracy to each of the two entropy thresholds -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Real JointCells Highest
variable {A C B : ℕ} {m : Mode} {p : Goal}

@[expose] def rate (H : ℕ) :=
  H^6 * Nat.clog 2 (2*H) + (1+H*Nat.clog 2 (2*H)) + 2

theorem rate_size {c : CellCase} (h : 4 ≤ c.H) :
    size c m ≤ rate c.H * (scale c.n+c.toContext.lack m+c.r) := by
  let d := scale c.n+c.toContext.lack m+c.r
  have hl : layers c m ≤ Nat.clog 2 (2*c.H) := Nat.clog_mono_right 2 (by omega)
  have hb : bits c m ≤ d := by unfold bits suffix d scale;omega
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left c.H hb) hl
  unfold size
  calc
    _ ≤ d + c.H*d*Nat.clog 2 (2*c.H) := Nat.add_le_add (by unfold d; omega) ht
    _ = (1+c.H*Nat.clog 2 (2*c.H))*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold rate;omega)

theorem screen {s : ℕ} (h : p.standard A (C*rate precision) m) (hs : s ≤ p.r) :
    Screen A C (p.cell s) m := by
  refine ⟨h.1,h.2.1,h.2.2.1,(by decide : 4 ≤ precision),(by decide : 4 ∣ precision),?_⟩
  rcases h.2.2.2 with h|h
  · left
    refine cheaper h ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (show precision^6 * Nat.clog 2 (2*precision) ≤ rate precision by
        unfold rate;exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (Nat.add_le_add_left hs _))
  right
  refine le_trans ?_ h
  have hr := (rate_size (m:=m) (c:=p.cell s) (by decide : 4 ≤ precision)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hs (scale p.n + p.lack m)))
  refine (Nat.mul_le_mul_left C (Nat.mul_le_mul_left ((p.ρ+1)^2) hr)).trans_eq ?_
  rw [Nat.mul_assoc C,Nat.mul_left_comm ((p.ρ+1)^2)]
  rfl

end PolylogExtractors.Maximum

end
