module

public import PEHighMeans
public import PEMarks
public import PEMixed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section
noncomputable section

/-! # Uniform supports and pullback of joint tests -/

section

open Classical

namespace PolylogExtractors

namespace Ordered

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {j n d t : ℕ}

open Compression

theorem uniform_pull {Z : Type} [Fintype Z] (f : Word n → Z) (g : Z → ℝ) :
    ∑ z, marginalLaw (fair n) f z * g z = avg (fun x => g (f x)) := by
  rw [← moved,Bit.fair_avg]

theorem image_source (f : Word n → Word d) (i : Function.Injective f) (l : j ≤ n) :
    Source (marginalLaw (fair n) f) j := by
  refine ⟨Net.marg_pos (fun _ => by unfold fair; positivity) f,?_,?_⟩
  · rw [Net.marg_sum]
    simp only [fair,sum_const,card_univ,nsmul_eq_mul,TV.card_real]
    field_simp
  intro y
  by_cases h : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [marginalLaw,i.eq_iff,sum_ite_eq',mem_univ,↓reduceIte,fair]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) l)
  push Not at h
  simp [marginalLaw,h]

theorem pull2 {m : ℕ} (f : Word n → Word d) (g : Word m → Word d)
    (w : Word d → Word d → ℝ) :
    (∑ x, ∑ y, marginalLaw (fair n) f x * marginalLaw (fair m) g y * w x y) =
      avg (fun x => avg (fun y => w (f x) (g y))) := by
  simp only [mul_assoc,← mul_sum]
  rw [uniform_pull]
  simp only [uniform_pull]

theorem split_sign (a b : X → Y → ℝ) (B : X → Y → Prop) (e : ℝ)
    (u : ∀ x y, a x y = sign (B x y)*b x y)
    (h : |∑ x, ∑ y, a x y| ≤ e) (k : |∑ x, ∑ y, b x y| ≤ e) :
    |∑ x, ∑ y, if B x y then b x y else 0| ≤ e := by
  have v (x y) : (if B x y then b x y else (0:ℝ)) = (a x y + b x y)/2 := by
    rw [u,sign]
    split <;> ring
  simp only [v,← sum_div,sum_add_distrib]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (abs_add_le _ _).trans (by linarith)

theorem mean_ind (s : Word d) : avg (fun z => ind (z = s)) = 1/(2:ℝ)^d := by
  have h (x : Word d) : ind (x = s) = if x = s then 1 else 0 := by
    by_cases e : x = s <;> simp [ind,e]
  simp only [avg,h,sum_ite_eq',mem_univ,↓reduceIte,TV.card_real]

theorem center (s : Word d) (k : Fin (j+1)) (z : Fin j → Word d) (b : Word d) (r : ℝ) :
    r * rest s k z * ind (b = s) - avg (fun t => r * rest s k z * ind (t = s)) =
      r * diff s k z b := by
  rw [Avg.cmul,mean_ind,diff]
  ring
end Ordered
end PolylogExtractors

end

/-! ## Uniform input laws and column averages -/

section

open Classical

namespace PolylogExtractors

open Finset

variable {X : Type} [Fintype X] {k : ℕ} {s : Finset X} {n : ℕ}

theorem from_flat (h : 2^k ≤ s.card) : Source (flat s) k := by
  have e : 0 < s.card := (by positivity : (0:ℕ) < 2^k).trans_le h
  refine ⟨fun x => ?_,?_,fun x => ?_⟩
  · unfold flat
    split <;> positivity
  · simp only [flat, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul]
    field_simp
  · unfold flat
    split
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    · positivity

theorem flat_sum (s : Finset X) (f : X → ℝ) :
    (∑ x, flat s x * f x) = (∑ x ∈ s, f x) / s.card := by
  simp only [flat, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← mul_sum, mul_one, div_eq_inv_mul]

theorem flat_avg (f : X → ℝ) :
    (∑ x, flat univ x * f x) = avg f := by
  rw [flat_sum, card_univ, avg]

theorem flat_pair {Y : Type} [Fintype Y] (s : Finset X) (f : X → Y → ℝ) :
    (∑ x, ∑ y, flat s x * flat univ y * 1 * f x y) =
    avg (fun y => ∑ x ∈ s, f x y) / s.card := by
  simp_rw [mul_one, mul_assoc, ← mul_sum, flat_avg]
  rw [flat_sum, Avg.sum]

end PolylogExtractors

end

/-! ## Expose an arbitrary short label before one seeded extraction -/

section

open Classical

namespace PolylogExtractors

namespace Tagging

open Finset Compression

variable {n k p a d u : ℕ} {E : Word d → Word k → Word p}

theorem strong {h : ℕ} (g : uniformError E h a)
    (T : Word d → Word p → ℝ) (b : ∀ s c, |T s c| ≤ 1)
    {S : Finset (Word k)} (m : 2^h ≤ S.card) :
    |avg fun s => ∑ x ∈ S, (T s (E s x) - avg (T s))| ≤
      S.card * (2 * (1/(2:ℝ)^a)) := by
  have q := (Replace.signed (fair d) (flat S) (fun _ _ => 1) (fun s _ => s) E b).trans
    (mul_le_mul_of_nonneg_left (g (flat S) (from_flat m)) (by norm_num : (0:ℝ) ≤ 2))
  have e : 0 < S.card := lt_of_lt_of_le (by positivity : (0:ℕ)<2^h) m
  simp only [TV.score,mul_one,mul_assoc,← mul_sum,flat_sum,Bit.fair_avg,Avg.div,
    abs_div,abs_of_pos (show (0:ℝ)<S.card by positivity)] at q
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp q

theorem small (T : Word d → Word p → ℝ) (b : ∀ s c, |T s c| ≤ 1)
    (S : Finset (Word k)) :
    |avg fun s => ∑ x ∈ S, (T s (E s x) - avg (T s))| ≤ (S.card:ℝ)*2 := by
  refine (Avg.abs_le _).trans (Avg.le fun s => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => (abs_sub _ _).trans ?_
  have e := (Avg.abs_le (T s)).trans (Avg.le (b s))
  linarith only [e,b s (E s x)]

theorem by_class {h : ℕ} (g : uniformError E h a) (e : h ≤ k-u-a)
    (T : Word d → Word p → ℝ) (b : ∀ s c, |T s c| ≤ 1)
    (S : Finset (Word k)) :
    |avg fun s => ∑ x ∈ S, (T s (E s x) - avg (T s))| ≤
      S.card * (2 * (1/(2:ℝ)^a)) + 2^k * (2 * (1/2^a)) / 2^u := by
  by_cases m : 2^h ≤ S.card
  · exact (strong g T b m).trans (le_add_of_nonneg_right (by positivity))
  refine (small _ b _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  by_cases z : S.card = 0
  · rw [z,Nat.cast_zero,zero_mul]
    positivity
  have l : h ≠ 0 := by intro v; rw [v,pow_zero] at m; omega
  have r : (S.card:ℝ) ≤ 2^h := by exact_mod_cast (le_of_not_ge m)
  have w : (S.card:ℝ) * 2^u * 2^a ≤ 2^k := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r
      (by positivity : (0:ℝ) ≤ 2^u)) (by positivity : (0:ℝ) ≤ 2^a)).trans ?_
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  field_simp
  linarith only [w]

theorem classified {h : ℕ} (g : uniformError E h a) (e : h ≤ k-u-a)
    (A : Word k → Word u) (T : Word u → Word d → Word p → ℝ)
    (b : ∀ i s c, |T i s c| ≤ 1) :
    |avg (fun s => avg fun x => T (A x) s (E s x)) -
      avg (fun s => avg fun x => avg (T (A x) s))| ≤ 4 * (1/(2:ℝ)^a) := by
  let S := fun i => univ.filter (fun x => A x = i)
  have cards : ∑ i, ((S i).card:ℝ) = 2^k := by
    simp only [S,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,
      card_univ,TV.card_real]
  have parts (s : Word d) :
      avg (fun x => T (A x) s (E s x) - avg (T (A x) s)) =
        (∑ i, ∑ x ∈ S i, (T i s (E s x) - avg (T i s))) / 2^k := by
    rw [avg,TV.card_real,← sum_fiberwise univ A]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun x h => ?_
    rw [(mem_filter.mp h).2]
  simp only [← Avg.sub,parts,Avg.div,Avg.sum univ,abs_div,abs_of_pos (by positivity :
    (0:ℝ)<2^k)]
  rw [div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s := univ) (fun i _ => by_class g e (T i) (b i) (S i))).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,cards,sum_const,card_univ,nsmul_eq_mul,TV.card_real]
  field_simp
  ring
end Tagging
end PolylogExtractors

end

/-! ## Comparing the deficit on consecutive intervals -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

/-- Logarithmic form of the probability mass. -/
theorem log_mass {x : ℝ} (hx : 0 < x) (j : ℕ) :
    log (pois x j) = -x + j * log x - log j.factorial := by
  rw [pois, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow]

private theorem compare_logs {a z : ℝ} (ha : 0 ≤ a) (hl : a < z) (hr : z < a + 1) :
    log (z+1) - log (a+1) + a * (log (z+1) - log z) < 1 := by
  have hz := ha.trans_lt hl
  rw [← log_div (by positivity) (by positivity), ← log_div (by positivity) hz.ne']
  have hp : (z+1)/(a+1) ≠ 1 := ne_of_gt ((one_lt_div (by positivity)).2 (by linarith))
  refine lt_of_lt_of_le (add_lt_add_of_lt_of_le
    (log_lt_sub_one_of_pos (by positivity) hp)
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) ha)) ?_
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)]

/-- Increasing both the mean and the index by one decreases the modal mass. -/
theorem down {j : ℕ} {z : ℝ} (hl : ↑j < z) (hr : z < ↑j + 1) :
    pois (z+1) (j+1) < pois z j := by
  have hz := (Nat.cast_nonneg j : (0:ℝ) ≤ j).trans_lt hl
  rw [← log_lt_log_iff (mass_pos (by positivity) _) (mass_pos hz _),
    log_mass (by positivity), log_mass hz, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
  linarith [compare_logs (Nat.cast_nonneg j) hl hr]

/-- Within a single interval the derivative of the unit increment is negative. -/
theorem slope_next {j : ℕ} {z : ℝ} (hl : ↑j < z) (hr : z < ↑j + 1) :
    slope (j+1) (z+1) < slope j z := by
  simp only [slope, Nat.cast_succ, add_sub_add_right_eq_sub]
  exact mul_lt_mul_of_pos_left (down hl hr) (by linarith)

private theorem diff_smooth (j : ℕ) (z : ℝ) :
    HasDerivAt (fun t => pieceFn j t - pieceFn (j+1) (t+1))
      (slope j z - slope (j+1) (z+1)) z := by
  have h := (deriv_piece (j+1) (z+1)).comp z ((hasDerivAt_id' z).add_const 1)
  rw [mul_one] at h
  exact (deriv_piece j z).fun_sub h

/-- The unit increment strictly decreases on the nonnegative half-line,
    including at integer endpoints. -/
theorem falling {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    loss (y+1) - loss y < loss (x+1) - loss x := by
  suffices loss x - loss (x+1) < loss y - loss (y+1) by linarith
  refine glue (f := fun t => loss t - loss (t+1))
    (fun j => increasing (g := fun t => pieceFn j t - pieceFn (j+1) (t+1))
      ?_ (fun z => (diff_smooth j z).differentiableAt) ?_) hx hxy
  · intro t ht
    have h' : ↑(j+1) ≤ t + 1 := by simpa using add_le_add_left ht.1 (1:ℝ)
    rw [piece ht.1 ht.2, piece h' (by rw [Nat.cast_succ]; linarith [ht.2])]
    rfl
  intro z hl hr
  rw [(diff_smooth j z).deriv]
  exact sub_pos.mpr (slope_next hl hr)

end Poisson
end PolylogExtractors

end

/-! ## Integer deficit estimates and monotonicity -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

/-- The logarithmic mean of two distinct positive numbers lies below their mean. -/
theorem log_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * (b - a) / (b + a) < log b - log a := by
  let f := fun t : ℝ => log t - 2 * (t-a) / (t+a)
  have hd (t : ℝ) (ht : a ≤ t) : HasDerivAt f
      (1/t - (2 * (t+a) - 2 * (t-a)) / (t+a)^2) t := by
    have h := ha.trans_le ht
    have he := (Real.hasDerivAt_log h.ne').fun_sub
      ((((hasDerivAt_id' t).sub_const a).const_mul 2).div
        ((hasDerivAt_id' t).add_const a) (by change t+a ≠ 0; positivity))
    simpa [f, div_eq_mul_inv] using he
  have hmono : StrictMonoOn f (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ht.1.le).deriv]
    have h := ha.trans ht.1
    field_simp
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht.1)]
  have hc := hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  simp only [f, sub_self, mul_zero, zero_div, sub_zero] at hc
  linarith

/-- The deficit at one. -/
theorem loss_one : loss 1 = 1 / exp 1 := by
  rw [at_floor (by norm_num)]
  simp [pois, Real.exp_neg]

/-- Logarithm of the normalized central mass. -/
theorem log_central (n : ℕ) (hn : 0 < (n : ℝ)) :
    log (loss n / √(n:ℝ)) =
      -(n:ℝ) + (n+1/2:ℝ) * log n - log n.factorial := by
  rw [at_floor hn.le, Nat.floor_natCast,
    log_div (mul_pos hn (mass_pos hn _)).ne' (by positivity),
    log_mul hn.ne' (mass_pos hn _).ne', log_sqrt hn.le, log_mass hn]
  ring

/-- A convenient separate positivity statement, including noninteger means. -/
theorem loss_pos {x : ℝ} (hx : 0 < x) : 0 < loss x := by
  rw [at_floor hx.le]
  exact mul_pos hx (mass_pos hx _)

/-- The normalization by square root is strictly increasing at the positive integers. -/
theorem central_up (n : ℕ) (hn : 1 ≤ n) :
    loss n / √(n:ℝ) < loss ((n+1:ℕ):ℝ) / √((n+1:ℕ):ℝ) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have h' : (0:ℝ) < ↑(n+1) := by positivity
  rw [← log_lt_log_iff (div_pos (loss_pos h) (by positivity))
    (div_pos (loss_pos h') (by positivity)), log_central _ h,
    log_central _ h', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    log_mul (by positivity) (by positivity)]
  have hgap := log_gap h (lt_add_one (n:ℝ))
  rw [div_lt_iff₀ (by positivity)] at hgap
  linarith

/-- Comparison at any two ordered positive integers. -/
theorem central_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    loss m / √(m:ℝ) ≤ loss n / √(n:ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (central_up n (hm.trans hn)).le

/-- Explicit lower bound at the first positive integer. -/
theorem central_min {n : ℕ} (hn : 1 ≤ n) :
    1 / exp 1 ≤ loss n / √(n:ℝ) := by
  simpa [loss_one] using central_le (m := 1) le_rfl hn

end Poisson

end PolylogExtractors

end
