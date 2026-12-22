module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PEJointCellsTarget
import Mathlib.Analysis.Calculus.Deriv.Pow

public section
noncomputable section

/-! # Poisson mass and the deficit on each unit interval -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

/-- Every mass is nonnegative, also at the degenerate parameter. -/
theorem mass_nonneg {z : ℝ} (hz : 0 ≤ z) (j : ℕ) : 0 ≤ pois z j := by
  unfold pois
  positivity

/-- A strictly positive mean gives positive mass at every index. -/
theorem mass_pos {z : ℝ} (hz : 0 < z) (j : ℕ) : 0 < pois z j := by
  unfold pois
  positivity

/-- A single mass is at most the full exponential series times its normalizer. -/
theorem mass_le_one {z : ℝ} (hz : 0 ≤ z) (j : ℕ) : pois z j ≤ 1 := by
  rw [pois, mul_div_assoc, exp_neg]
  exact (inv_mul_le_iff₀ (exp_pos z)).2 (by simpa using pow_div_factorial_le_exp z hz j)

/-- Recurrence in the index, in a form that also holds at zero. -/
theorem mass_rec (z : ℝ) (j : ℕ) : (↑j + 1) * pois z (j + 1) = z * pois z j := by
  rw [pois, pois, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

private theorem truncated_sum (z : ℝ) (j : ℕ) (hj : ↑j ≤ z) :
    (∑ i ∈ Finset.range (j+1), pos (z - i) * pois z i) = z * pois z j := by
  induction j with
  | zero =>
    simp [pos, max_eq_left (show 0 ≤ z by simpa using hj)]
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    rw [Finset.sum_range_succ, ih (by linarith), Nat.cast_succ, pos, max_eq_left (by linarith)]
    rw [← mass_rec]
    ring

/-- The shortfall is the mean times the Poisson mass at the floor of the mean. -/
theorem at_floor {z : ℝ} (hz : 0 ≤ z) : loss z = z * pois z ⌊z⌋₊ :=
  truncated_sum z ⌊z⌋₊ (Nat.floor_le hz)

/-- The left formula remains valid at the right endpoint. -/
theorem piece {j : ℕ} {z : ℝ} (hl : ↑j ≤ z) (hr : z ≤ ↑j + 1) :
    loss z = z * pois z j := by
  have hz : 0 ≤ z := le_trans (Nat.cast_nonneg _) hl
  rw [at_floor hz]
  rcases hr.eq_or_lt with rfl | hlt
  · rw [Nat.floor_add_one (Nat.cast_nonneg _), Nat.floor_natCast, mass_rec]
  · rw [(Nat.floor_eq_iff hz).2 ⟨hl, hlt⟩]

/-- The smooth function extending the deficit on the j-th interval. -/
@[expose] def pieceFn (j : ℕ) (z : ℝ) := z * pois z j

/-- Its derivative, defined on the whole line. -/
@[expose] def slope (j : ℕ) (z : ℝ) := (↑j + 1 - z) * pois z j

/-- Compute the derivative using one positive exponent even for the first piece. -/
theorem deriv_piece (j : ℕ) (z : ℝ) :
    HasDerivAt (pieceFn j) (slope j z) z := by
  have h := (((hasDerivAt_id' z).neg.exp.mul
    ((hasDerivAt_id' z).pow (j+1))).div_const (j.factorial : ℝ))
  have fe : pieceFn j = (fun t : ℝ => exp (-t) * t^(j+1) / j.factorial) := by
    funext t
    simp only [pieceFn, pois, pow_succ]
    ring
  rw [fe]
  convert h using 1
  simp only [Pi.neg_apply, Pi.pow_apply, slope, pois, Nat.cast_succ, Nat.add_sub_cancel,
    pow_succ]
  ring

/-- Interior slope is strictly positive and strictly below one. -/
theorem slope_bounds {j : ℕ} {z : ℝ} (hl : ↑j < z) (hr : z < ↑j + 1) :
    0 < slope j z ∧ slope j z < 1 := by
  have hz := lt_of_le_of_lt (Nat.cast_nonneg j : (0:ℝ) ≤ j) hl
  unfold slope
  exact ⟨mul_pos (by linarith) (mass_pos hz _),
    lt_of_lt_of_le (mul_lt_of_lt_one_left (mass_pos hz _) (by linarith))
      (mass_le_one hz.le _)⟩

/-- Glue strict comparisons on closed unit intervals at their common endpoints. -/
theorem glue {f : ℝ → ℝ}
    (hf : ∀ j : ℕ, StrictMonoOn f (Set.Icc (↑j : ℝ) (↑j + 1)))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : f x < f y := by
  suffices ∀ n : ℕ, ∀ z : ℝ, z ≤ ↑n + 1 → x < z → f x < f z from
    this ⌊y⌋₊ y (Nat.lt_floor_add_one y).le hxy
  intro n
  induction n with
  | zero =>
    intro z hz h
    exact hf 0 ⟨by simpa, by linarith⟩ ⟨by simpa using hx.trans h.le, hz⟩ h
  | succ n ih =>
    intro z hz h
    by_cases hl : ↑(n+1) ≤ x
    · exact hf (n+1) ⟨hl, h.le.trans hz⟩ ⟨hl.trans h.le, hz⟩ h
    push Not at hl
    by_cases hu : z ≤ ↑(n+1)
    · exact ih z (by simpa using hu) h
    push Not at hu
    refine (ih (↑(n+1)) (by simp) hl).trans ?_
    exact hf (n+1) ⟨le_rfl, by linarith⟩ ⟨hu.le, hz⟩ hu

/-- A differentiable representative for comparisons on a closed interval. -/
theorem increasing {f g : ℝ → ℝ} {a b : ℝ}
    (eq : ∀ z ∈ Set.Icc a b, f z = g z)
    (smooth : ∀ z, DifferentiableAt ℝ g z)
    (rises : ∀ z, a < z → z < b → 0 < deriv g z) : StrictMonoOn f (Set.Icc a b) := by
  have hg := strictMonoOn_of_deriv_pos (convex_Icc a b)
    (show ContinuousOn g (Set.Icc a b) from
      fun z _ => (smooth z).continuousAt.continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      exact rises z hz.1 hz.2)
  intro x hx y hy h
  rw [eq x hx, eq y hy]
  exact hg hx hy h

/-- Strict increase, also across a junction. -/
theorem increasing_loss {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : loss x < loss y := by
  refine glue (f := loss) (fun j => increasing (g := pieceFn j)
    (fun _ hz => piece hz.1 hz.2) (fun z => (deriv_piece j z).differentiableAt) ?_) hx hxy
  intro z hl hr
  rw [(deriv_piece j z).deriv]
  exact (slope_bounds hl hr).1

/-- A strict unit Lipschitz bound for two distinct nonnegative arguments. -/
theorem loss_lip {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : loss y - loss x < y - x := by
  suffices x - loss x < y - loss y by linarith
  refine glue (f := fun z => z - loss z) (fun j => increasing (g := fun z => z - pieceFn j z)
    (fun _ hz => congrArg _ (piece hz.1 hz.2))
    (fun z => ((hasDerivAt_id' z).sub (deriv_piece j z)).differentiableAt) ?_) hx hxy
  intro z hl hr
  change 0 < deriv ((fun x : ℝ => x) - pieceFn j) z
  rw [((hasDerivAt_id' z).sub (deriv_piece j z)).deriv]
  exact sub_pos.mpr (slope_bounds hl hr).2

/-- The deficit is monotone and nonexpanding on the positive half-line. -/
theorem ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    loss x ≤ loss y ∧ loss y - loss x ≤ y - x := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  exact ⟨(increasing_loss hx h).le, (loss_lip hx h).le⟩

end Poisson
end PolylogExtractors

end

/-! ## Poisson expectations for deficit, falling factorials and exponential tests -/

section

open Classical

namespace PolylogExtractors

namespace Majorant

open Finset Real

variable {n m j k H W : ℕ} {z a b r : ℝ}

/-- A convergent series giving the Poisson expectation when `z ≥ 0`. -/
@[expose] def Mean (z : ℝ) (f : ℕ → ℝ) (a : ℝ) :=
  HasSum (fun n => f n * pois z n) a

namespace Mean

variable {f g : ℕ → ℝ}

theorem cong (h : Mean z f a) (e : ∀ i, f i = g i) (d : a = b) : Mean z g b := by
  rw [← funext e,← d]
  exact h

theorem mono (h : Mean z f a) (k : Mean z g b) (hz : 0 ≤ z) (e : ∀ i, f i ≤ g i) :
    a ≤ b := hasSum_le (fun i => mul_le_mul_of_nonneg_right (e i) (Poisson.mass_nonneg hz i))
      (show HasSum _ _ from h) (show HasSum _ _ from k)

theorem scale (h : Mean z f a) (c : ℝ) : Mean z (fun i => c*f i) (c*a) := by
  unfold Mean at *
  simpa only [mul_assoc] using h.mul_left c

theorem add (h : Mean z f a) (k : Mean z g b) :
    Mean z (fun i => f i + g i) (a+b) := by
  unfold Mean at *
  simpa only [add_mul] using h.add k

theorem law (z : ℝ) : HasSum (pois z) 1 := by
  have t : HasSum (fun n : ℕ => z^n/(n.factorial:ℝ)) (exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  unfold pois
  simpa only [← mul_div_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero]
    using t.mul_left (exp (-z))

theorem const (z c : ℝ) : Mean z (fun _ => c) c := by
  unfold Mean
  simpa only [mul_one] using (law z).mul_left c

theorem deficit (z : ℝ) : Mean z (fun i => pos (z - i)) (loss z) := by
  unfold Mean loss
  apply hasSum_sum_of_ne_finset_zero
  intro i h
  have l : (i:ℝ) > z := lt_of_lt_of_le (Nat.lt_floor_add_one z) (by
    rw [Finset.mem_range,not_lt] at h
    exact_mod_cast h)
  simp [pos,max_eq_right (sub_nonpos.mpr l.le)]

theorem falling (z : ℝ) (j : ℕ) :
    Mean z (fun i => (i.descFactorial j : ℝ)) (z^j) := by
  unfold Mean
  rw [← hasSum_nat_add_iff' j]
  have zt : (∑ i ∈ range j, (i.descFactorial j : ℝ) * pois z i) = 0 :=
    sum_eq_zero fun i hi => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hi),Nat.cast_zero,zero_mul]
  have id (n : ℕ) : ((n+j).descFactorial j : ℝ) * pois z (n+j) = z^j * pois z n := by
    have q := Nat.factorial_mul_descFactorial (Nat.le_add_left j n)
    rw [Nat.add_sub_cancel] at q
    rw [pois,pois,← q,Nat.cast_mul,pow_add]
    have h : 0 < (n+j).descFactorial j :=
      Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
    field_simp
  simp only [id,zt,sub_zero]
  simpa only [mul_one] using (law z).mul_left (z^j)

theorem mgf (z t : ℝ) :
    Mean z (fun i => exp (t*(i-z))) (exp (z*(exp t-1-t))) := by
  let c := exp (z*(exp t-1-t))
  have h := (law (z*exp t)).mul_left c
  rw [mul_one] at h
  apply HasSum.congr_fun h
  intro i
  unfold pois c
  rw [mul_pow,← exp_natCast_mul,← mul_div_assoc,← mul_div_assoc]
  have q : exp (z*(exp t-1-t)) * exp (-(z*exp t)) * exp (i*t) =
      exp (t*(i-z))*exp (-z) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← q]
  ring

end Mean
end Majorant
end PolylogExtractors

end

/-! ## Newton interpolation with coefficient bounds from the integer mesh -/

section

open Classical

namespace PolylogExtractors

namespace Majorant

open Finset Real

variable {n m j k H W : ℕ} {z a b r : ℝ}

/-- A coefficient in the falling-factorial basis. -/
@[expose] def coeff (f : ℝ → ℝ) (j : ℕ) :=
  ((fwdDiff (1:ℝ))^[j] f 0) / (j.factorial:ℝ)

/-- A truncated Newton interpolant, evaluated at a count. -/
@[expose] def expand (c : ℕ → ℝ) (m n : ℕ) :=
  ∑ j ∈ range m, c j * (n.descFactorial j : ℝ)

theorem mesh (f : ℝ → ℝ) (j n : ℕ) (b : ∀ i : ℕ, i ≤ j → |f (↑(n+i))| ≤ a) :
    |(fwdDiff (1:ℝ))^[j] f n| ≤ 2^j * a := by
  induction j generalizing n with
  | zero => simpa using b 0 le_rfl
  | succ j ih =>
    have l := ih n (fun i h => b i (by omega))
    have r := ih (n+1) (fun i h => by
      rw [show n+1+i = n+(i+1) by omega]
      exact b _ (by omega))
    rw [Nat.cast_add,Nat.cast_one] at r
    rw [Function.iterate_succ_apply',fwdDiff,pow_succ]
    apply (abs_sub _ _).trans
    linarith only [l,r]

theorem mesh_zero (f : ℝ → ℝ) (j : ℕ) (b : ∀ i : ℕ, i ≤ j → |f i| ≤ a) :
    |coeff f j| ≤ (2^j*a)/(j.factorial:ℝ) := by
  rw [coeff,abs_div,abs_of_pos (by positivity : (0:ℝ) < j.factorial)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa using mesh (a := a) f j 0 (by simpa using b)

theorem term (f : ℝ → ℝ) (j n : ℕ) :
    coeff f j * n.descFactorial j = n.choose j • ((fwdDiff (1:ℝ))^[j] f 0) := by
  rw [coeff,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,nsmul_eq_mul]
  field_simp

theorem newton (f : ℝ → ℝ) (n : ℕ) : expand (coeff f) (n+1) n = f n := by
  simp only [expand,term]
  simpa using (shift_eq_sum_fwdDiff_iter (1:ℝ) f n 0).symm

theorem interpolate (f : ℝ → ℝ) (e : n < m) : expand (coeff f) m n = f n := by
  conv_rhs => rw [← newton f n]
  symm
  apply sum_subset (range_mono e)
  intro i _ hi
  rw [mem_range,not_lt] at hi
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero]

theorem reproduce (P : Polynomial ℝ) (q : P.natDegree ≤ H) (n : ℕ) :
    expand (coeff P.eval) (H+1) n = P.eval (n:ℝ) := by
  rcases lt_or_ge n (H+1) with h|h
  · exact interpolate _ h
  conv_rhs => rw [← newton P.eval n]
  apply sum_subset (range_mono (by omega : H+1 ≤ n+1))
  intro i _ hi
  rw [mem_range,not_lt] at hi
  rw [coeff,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := P) (show P.natDegree < i by omega)]
  simp
end Majorant
end PolylogExtractors

end

/-! ## Bounds for the factorial and the positive deficit -/

section

open Classical

namespace PolylogExtractors

namespace Majorant

open Finset Real

variable {n m j k H W : ℕ} {z a b r : ℝ}

theorem factorial_bound (H : ℕ) : (H:ℝ)^H / H.factorial ≤ 3^H := by
  refine (pow_div_factorial_le_exp _ (Nat.cast_nonneg _) H).trans ?_
  simpa only [mul_one] using (exp_natCast_mul H 1).le.trans
    (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le H)

theorem bound_small {n : ℕ} (hz : 0 ≤ z) :
    0 ≤ pos (z-n) ∧ pos (z-n) ≤ z :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (Nat.cast_nonneg _)) hz⟩
end Majorant
end PolylogExtractors

end

/-! ## The second centered moment of the Poisson law -/

section

open Classical

namespace PolylogExtractors

namespace Majorant

open Finset Real

variable {n m j k H W : ℕ} {z a b r : ℝ}

theorem square (z : ℝ) : Mean z (fun n => ((n:ℝ)-z)^2) z := by
  have m := ((Mean.falling z 2).add ((Mean.falling z 1).scale (1-2*z))).add
    (Mean.const z (z^2))
  refine m.cong (fun n => ?_) (by ring)
  cases n <;> simp [Nat.descFactorial_succ]
  ring

open Polynomial

end Majorant
end PolylogExtractors

end
