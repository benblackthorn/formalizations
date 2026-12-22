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
variable {u s : ℕ}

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

/-- Fixed order `2³⁸` of the factorial moment estimate for the length comparison. -/
@[expose] def precision : ℕ := 2^38

theorem ordinary_margin {q u s : ℕ} (h : u ≤ q) :
    phi (2^(q+s)) (2^u) ((2:ℝ)^s) * √((2:ℝ)^s) ≤ 0.45 := by
  have hx : 0 < (2:ℝ)^s := by positivity
  have hJ : 0 < (2:ℕ)^u := by positivity
  have hr := Shortfall.dyadic_fit h s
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

/-- The cell loss `s` equals `r` or drops by one in specified small-deficit cases. -/
@[expose] def Eligible (p : Goal) (m : Mode) (s : ℕ) : Prop :=
  p.r = s ∨ p.r = s+1 ∧ (p.lack m = 1 ∨ p.lack m = 2 ∧ (p.u = 0 ∨ 2 ≤ s) ∨
    p.lack m = 3 ∧ p.u = 0 ∧ s = 0)

/-- Use the goal’s entropy and observation parameters with loss `s` and fixed moment order. -/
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

/-- Common coefficient covering the general and permutation costs at moment order `H`. -/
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

/-! # The cost hypothesis leaves the requisite slack for the lower bound -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Real JointCells Highest
variable {A C B : ℕ} {m : Mode} {p : Goal}

theorem factor (c : 1 ≤ C) : 2 ≤ C*rate precision :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ c)

theorem room (hc : 2 ≤ C) (h : p.standard A C m) :
    p.u+p.r+24 ≤ p.small ∧ p.ρ ≤ p.n := by
  have hb : p.small ≤ p.n := (min_le_left _ _).trans h.2.1
  have hw : 20 ≤ scale p.n := Nat.le_add_right _ _
  have he : C*(scale p.n+p.u+p.r)*(p.ρ+1)^2 ≤ p.small := by
    rcases h.2.2.2 with h|h
    · exact needed h hb
    rw [Nat.mul_assoc,Nat.mul_comm (scale p.n+p.u+p.r)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.le_add_left _ _) _) _))).trans h
  have hr : C*(scale p.n+p.u+p.r) ≤ p.small :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans he
  have hv := (Nat.mul_le_mul_right (scale p.n+p.u+p.r) hc).trans hr
  have hy : p.ρ+1 ≤ p.small :=
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))).trans he
  omega

theorem minimum (h : p.u+p.r+24 ≤ p.small) :
    24 ≤ p.k₁ ∧ 24 ≤ p.k₂ ∧ p.u+p.r ≤ p.available m := by
  unfold Context.small at h
  cases m <;> simp only [Context.available,cond] <;> omega

end PolylogExtractors.Maximum

end

/-! ## Families of constructions with a common input format -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

/-- Admissible goals paired with two input words of the specified width. -/
abbrev Inputs (T : Goal → Prop) := Calls (fun i : Subtype T => i.val.n)
/-- Common width of the two word arguments in an evaluation call. -/
abbrev width (z : Inputs T) := z.1.val.n
/-- Initial registers containing goal parameters followed by the two encoded input words. -/
abbrev tape (z : Inputs T) :=
  registers (z.1.val.data ++ [number z.2.1,number z.2.2])

/-- Uniform construction at length `L` meeting the error target with 24 bits of entropy slack. -/
abbrev Attain (T : Goal → Prop) (m : Mode) (L : Goal → ℕ) :=
  Construct (fun i : Subtype T => i.val.n) (fun i => L i.val) (fun i => i.val.data)
    (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧ withError i.val m F)

theorem Attain.resize {M : Goal → ℕ} (h : Attain T m L)
    (he : ∀ p, T p → L p = M p) : Attain T m M := by
  obtain ⟨F,hg,hp⟩ := h
  refine ⟨fun i z => Strip.relabel (he i.val i.property) (F i z),?_,
    hp.relabel (fun z => he z.1.val z.1.property)⟩
  intro i
  refine ⟨(hg i).1,?_⟩
  exact (show ∀ {d} (e : L i.val = d), withError i.val m
      (fun z => Strip.relabel e (F i z)) from
    fun e => by cases e;exact (hg i).2) (he i.val i.property)

/-- A register program computes `f` on the goal in every admissible call. -/
abbrev FitsOn (T : Goal → Prop) (f : Goal → ℕ) :=
  Program (fun z : Inputs T => width z) tape (fun z => f z.1.val)

/-- A register program returns the truth value of `P` on goals satisfying `T`. -/
@[expose] def Decides (T P : Goal → Prop) :=
  FitsOn T (fun p => if P p then 1 else 0)

end PolylogExtractors.Maximum

end

/-! ## A numerical decision between programs on complementary domains -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

theorem Attain.toggle (d : Decides T P)
    (u : Attain (fun p => T p ∧ P p) m L)
    (w : Attain (fun p => T p ∧ ¬ P p) m L) :
    Attain T m L := by
  obtain ⟨F,hg,hp⟩ := u
  obtain ⟨G,gg,gp⟩ := w
  refine ⟨fun i => if h : P i.val then F ⟨i.val,i.property,h⟩ else
      G ⟨i.val,i.property,h⟩,?_,?_⟩
  · intro i
    by_cases h : P i.val
    · simp only [h,↓reduceDIte]
      exact hg ⟨i.val,i.property,h⟩
    simp only [h,↓reduceDIte]
    exact gg ⟨i.val,i.property,h⟩
  let b (z : Inputs T) := if P z.1.val then 1 else 0
  apply Program.promisedLE (.const 1) (show Program width tape b from d)
  · let Y := {z : Inputs T // 1 ≤ b z}
    have t (z : Y) : P z.val.1.val := by
      by_contra h
      have := z.property
      simp [b,h] at this
    refine Program.agree (hp.lift (fun z : Y =>
      ⟨⟨z.val.1.val,z.val.1.property,t z⟩,z.val.2⟩) 0 (Bounded.self _) (fun _ _ => rfl)) ?_
    intro z
    simp only [t z,↓reduceDIte]
  let Y := {z : Inputs T // ¬ 1 ≤ b z}
  have t (z : Y) : ¬ P z.val.1.val := by
    intro h
    have := z.property
    simp [b,h] at this
  refine Program.agree (gp.lift (fun z : Y =>
    ⟨⟨z.val.1.val,z.val.1.property,t z⟩,z.val.2⟩) 0 (Bounded.self _) (fun _ _ => rfl)) ?_
  intro z
  simp only [t z,↓reduceDIte]

end PolylogExtractors.Maximum

end

/-! ## Loading numerical parameters and the two source words -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

/-- Programs reading the six numerical goal parameters from the input registers. -/
structure Registers (T : Goal → Prop) : Prop where
  n : FitsOn T (fun p => p.n)
  x : FitsOn T (fun p => p.k₁)
  y : FitsOn T (fun p => p.k₂)
  u : FitsOn T (fun p => p.u)
  rho : FitsOn T (fun p => p.ρ)
  r : FitsOn T (fun p => p.r)

theorem inputs (hc : 2 ≤ C) (a : ∀ p, T p → p.standard A C m) : Registers T := by
  have b := Bounded.self (fun z : Inputs T => width z)
  have h (z : Inputs T) := a _ z.1.property
  have t (z : Inputs T) := room hc (h z)
  have hu (z : Inputs T) : z.1.val.u + z.1.val.r + 24 ≤ z.1.val.n :=
    (t z).1.trans ((min_le_left _ _).trans (h z).2.1)
  refine ⟨Program.reg 0 (fun _ => rfl) b.fits,Program.reg 1 (fun _ => rfl) ?_,
    Program.reg 2 (fun _ => rfl) ?_,Program.reg 3 (fun _ => rfl) ?_,
    Program.reg 4 (fun _ => rfl) ?_,Program.reg 5 (fun _ => rfl) ?_⟩
  · exact (b.of_le fun z => (h z).2.1).fits
  · exact (b.of_le fun z => (h z).2.2.1).fits
  · exact (b.of_le fun z => (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (hu z))).fits
  · exact (b.of_le fun z => (t z).2).fits
  exact (b.of_le fun z => (Nat.le_add_left _ _).trans
    ((Nat.le_add_right _ _).trans (hu z))).fits

theorem word₁ : Program (fun z : Inputs T => width z) tape (fun z => number z.2.1) :=
  Program.reg 6 (fun _ => rfl) ((Bounded.self _).word _)

theorem word₂ : Program (fun z : Inputs T => width z) tape (fun z => number z.2.2) :=
  Program.reg 7 (fun _ => rfl) ((Bounded.self _).word _)

theorem Registers.lack (g : Registers T) (m : Mode) :
    FitsOn T (fun p => p.lack m) := by
  cases m
  · exact ((g.n.add g.n).sub (g.x.add g.y)).add g.u
  exact (g.n.sub g.x).add g.u

end PolylogExtractors.Maximum

end

/-! ## An injective output at half error -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Finset

variable {k m u : ℕ} {X : Type} [Fintype X]

private theorem part (μ : X → ℝ) (s : Source μ k) (F : X → Word m)
    (i : Function.Injective F) (T : Word m → ℝ) (h : ∀ z, 0 ≤ T z ∧ T z ≤ 1)
    (S : Finset X) :
    ∑ x ∈ S, μ x * (T (F x) - avg T) ≤ (2:ℝ)^m / 2^k / 4 := by
  let r := avg T
  have a : 0 ≤ r := by
    unfold r avg
    exact div_nonneg (sum_nonneg fun z _ => (h z).1) (by positivity)
  have b : r ≤ 1 := by
    unfold r avg
    rw [TV.card_real,div_le_iff₀ (by positivity)]
    have t := sum_le_sum (s := univ) fun z _ => (h z).2
    simpa only [sum_const,nsmul_eq_mul,card_univ,TV.card_real,mul_one,one_mul] using t
  have c : ∑ x ∈ S, T (F x) ≤ ∑ z, T z := by
    rw [← sum_image (f := T) i.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => (h z).1
  have d : ∑ z, T z = r * 2^m := by
    unfold r avg
    rw [TV.card_real, div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ ∑ x ∈ S, (1 / (2:ℝ)^k) * (T (F x) * (1-r)) := by
      refine sum_le_sum fun x _ => ?_
      exact (mul_le_mul_of_nonneg_left
        (show T (F x) - r ≤ T (F x) * (1-r) by nlinarith [(h (F x)).2]) (s.1 x)).trans
          (mul_le_mul_of_nonneg_right (s.2.2 x)
            (mul_nonneg (h (F x)).1 (sub_nonneg.mpr b)))
    _ = 1 / (2:ℝ)^k * ((∑ x ∈ S, T (F x)) * (1-r)) := by rw [← mul_sum,← sum_mul]
    _ ≤ 1 / (2:ℝ)^k * (r * 2^m * (1-r)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (c.trans_eq d) (sub_nonneg.mpr b)) (by positivity)
    _ = (2:ℝ)^m / 2^k * (r*(1-r)) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_one_div _ 4]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r-1/2)]) (by positivity)

theorem view (μ : X → ℝ) (s : Source μ k) (F : X → Word m)
    (i : Function.Injective F) (A : X → Word u) (v : m+u = k+1)
    (T : Word u → Word m → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) :
    ∑ x, μ x * (T (A x) (F x) - avg (T (A x))) ≤ 1/2 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := A) (fun _ _ => mem_univ _)]
  apply le_trans (b := ∑ _a : Word u, (2:ℝ)^m / 2^k / 4)
  · refine sum_le_sum fun a _ => ?_
    apply le_trans _ (part μ s F i _ (h a) (univ.filter fun x => A x = a))
    refine sum_le_sum fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real]
  calc
    _ = (2:ℝ)^(m+u) / 2^k / 4 := by rw [pow_add]; ring
    _ ≤ 1/2 := by rw [v,pow_succ]; field_simp; norm_num

end Boundary
end PolylogExtractors

end

/-! ## The exact and half-error bounds for an injective map -/

section

open Classical Finset

namespace PolylogExtractors.Maximum.Endpoints
open Highest
variable {X : Type} [Fintype X] {n k l b u : ℕ} {ε : ℝ}

/-- Endpoint regimes for injective outputs with exact uniformity or error allowance at least
half. -/
@[expose] def Case (k u b : ℕ) (ε : ℝ) :=
  (b+u = k+1 ∧ 1/2 ≤ ε) ∨ (b = k ∧ u = 0 ∧ 0 ≤ ε)

theorem exact_view {μ : X → ℝ} (s : Source μ k) (F : X → Word k)
    (i : Function.Injective F) (T : Word k → ℝ) (h : ∀ z, 0 ≤ T z) :
    ∑ x, μ x * (T (F x) - avg T) ≤ 0 := by
  have c : ∑ x, T (F x) ≤ ∑ z, T z := by
    rw [← sum_image (f := T) i.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => h z
  simp only [mul_sub,sum_sub_distrib,← sum_mul,s.2.1,one_mul]
  apply sub_nonpos.mpr
  calc
    _ ≤ ∑ x, 1/(2:ℝ)^k * T (F x) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (s.2.2 x) (h _)
    _ = (∑ x, T (F x)) / (2:ℝ)^k := by rw [← mul_sum,one_div,inv_mul_eq_div]
    _ ≤ _ := by unfold avg;rw [TV.card_real];exact div_le_div_of_nonneg_right c (by positivity)

theorem endpoints (μ : X → ℝ) (s : Source μ k) (F : X → Word b)
    (i : Function.Injective F) (A : X → Word u) (v : Case k u b ε)
    (T : Word u → Word b → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) :
    ∑ x, μ x * (T (A x) (F x) - avg (T (A x))) ≤ ε := by
  rcases v with ⟨v,hv⟩|⟨rfl,rfl,hv⟩
  · exact (Boundary.view μ s F i A v T h).trans hv
  have ha : A = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  rw [ha]
  exact (exact_view s F i (T 0) (fun z => (h 0 z).1)).trans hv

/-! ## Revealing either variable at the endpoints -/

variable {μ ν : Word n → ℝ}

theorem pair (p : Source μ k) (q : Source ν l) (A : Word n → Word n → Word u)
    {F : Word n → Word n → Word b} (i : Function.Injective (Function.uncurry F))
    (w : Case (k+l) u b ε) :
    distance μ ν (fun _ _ => 1) A F ≤ ε := by
  obtain ⟨T,h,e⟩ := TV.optimal μ ν (fun _ _ => 1) A F
  rw [← e]
  let z := fun r : Word n × Word n => μ r.1 * ν r.2
  have s : Source z (k+l) := by
    refine ⟨fun r => mul_nonneg (p.1 _) (q.1 _),?_,fun r => ?_⟩
    · simp only [z,Fintype.sum_prod_type,← mul_sum,q.2.1,mul_one,p.2.1]
    · exact (mul_le_mul (p.2.2 _) (q.2.2 _) (q.1 _) (by positivity)).trans_eq
        (by rw [pow_add,div_mul_div_comm,one_mul])
  simpa only [TV.score,z,Fintype.sum_prod_type,Function.uncurry,mul_one] using
    endpoints z s _ i (Function.uncurry A) w T h

theorem rows (p : Source μ k) (q : Source ν l) (A : Word n → Word n → Word u)
    {F : Word n → Word n → Word b} (i : ∀ x, Function.Injective (F x))
    (w : Case l u b ε) :
    distance μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F ≤ ε := by
  obtain ⟨T,h,e⟩ := TV.optimal μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F
  rw [← e]
  simp only [TV.score,mul_one,mul_assoc,← mul_sum]
  apply le_trans (b := ∑ x, μ x * ε)
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (endpoints ν q _ (i x) (A x) w (fun a => T (x,a)) (fun a => h _)) (p.1 x)
  rw [← sum_mul,p.2.1,one_mul]

/-! ## The uncompressed words and one optional padding bit -/

/-- Concatenate the pair in pair mode and retain the supplied sum in sum mode. -/
@[expose] def raw (m : Mode) (z : Word n × Word n) : Word (Disclosure.ambient m n) :=
  match m with
  | .pair => Fin.append z.1 z.2
  | .sum => z.1

/-- Append `d` zero bits to the full pair or sum. -/
@[expose] def pad (m : Mode) (d : ℕ) (z : Word n × Word n) :=
  Fin.append (raw m z) (0 : Word d)

theorem pad_inj {x y : Word n} {d : ℕ} (h : Fin.append x (0 : Word d) =
    Fin.append y (0 : Word d)) : x = y := by
  funext i
  rw [← Fin.append_left x (0 : Word d) i,h,Fin.append_left]

theorem uncompressed {p : Goal} {m : Mode} {d : ℕ}
    (h : Case (p.available m) p.u (Disclosure.ambient m p.n+d) ε) :
    secure p.toContext m ε (pad m d) := by
  intro μ ν G a b _
  cases m
  · exact pair a b G (fun _ _ e => (Fin.appendEquiv p.n p.n).injective (pad_inj e)) h
  refine ⟨?_,fun eq => ?_⟩
  · rw [TV.flip]
    exact rows b a (fun y x => G x y) (fun _ _ _ e => add_right_cancel (pad_inj e)) h
  exact rows a b G (fun _ _ _ e => add_left_cancel (pad_inj e)) (eq ▸ h)

end PolylogExtractors.Maximum.Endpoints

end
