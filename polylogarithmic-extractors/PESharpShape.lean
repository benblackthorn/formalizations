module

public import PEBorderCost
import PERationals

public section
noncomputable section

/-! # One-sided derivatives by reflection of a Poisson piece -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

/-- Normalized product of Poisson pieces giving binomial loss on `[j,j+1]` for `j < R`. -/
@[expose] def branch (R j : ℕ) (x : ℝ) :=
  pieceFn j x * pieceFn (R-j-1) (R-x) / loss R

/-- Derivative of the binomial deficit inside the `j`th unit interval for `j < R`. -/
@[expose] def grad (R j : ℕ) (x : ℝ) :=
  (Poisson.slope j x * loss (R-x) - loss x * Poisson.slope (R-j-1) (R-x)) / loss R

theorem other_side (h : j < R) (hl : (j:ℝ) ≤ x) (hu : x ≤ (j:ℝ)+1) :
    (↑(R-j-1):ℝ) ≤ R-x ∧ (R:ℝ)-x ≤ ↑(R-j-1)+1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ R-j), Nat.cast_one, Nat.cast_sub h.le]
  constructor <;> linarith

theorem formula (h : j < R) (hl : (j:ℝ) ≤ x) (hu : x ≤ (j:ℝ)+1) :
    binLoss R x = branch R j x := by
  have hv := other_side h hl hu
  have hk : (j:ℝ)+1 ≤ R := by exact_mod_cast h
  rw [product (by omega) ((Nat.cast_nonneg _).trans hl) (hu.trans hk),
    piece hl hu, piece hv.1 hv.2]
  rfl

theorem derivative (h : j < R) (hl : (j:ℝ) ≤ x) (hu : x ≤ (j:ℝ)+1) :
    HasDerivAt (branch R j) (grad R j x) x := by
  have hv := other_side h hl hu
  have h₁ := (deriv_piece (R-j-1) (R-x)).comp x ((hasDerivAt_id' x).const_sub (R:ℝ))
  have h₂ := ((deriv_piece j x).mul h₁).div_const (loss R)
  rw [grad, piece hl hu, piece hv.1 hv.2]
  unfold branch
  simpa only [Function.comp_def, Pi.mul_apply, pieceFn, mul_one, mul_neg,
    sub_eq_add_neg] using h₂

theorem interior_derivative (h : j < R) (hl : (j:ℝ) < x) (hu : x < (j:ℝ)+1) :
    HasDerivAt (binLoss R) (grad R j x) x := by
  apply (derivative h hl.le hu.le).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hl hu] with t ht
  exact formula h ht.1.le ht.2.le

end PolylogExtractors.Bin

end

/-! ## Strict decrease on each open piece and the jump at an integer -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

theorem grad_falls (hj : j < R) (hl : (j:ℝ) < x) (hu : y < (j:ℝ)+1)
    (hxy : x < y) : grad R j y < grad R j x := by
  have hx := (Nat.cast_nonneg j).trans_lt hl
  have hb : (j:ℝ)+1 ≤ R := by exact_mod_cast hj
  have hy : 0 < (R:ℝ)-y := by linarith
  have hn : (0:ℝ) < R := by linarith
  have hf : (↑(R-j-1):ℝ) < R-y ∧ (R:ℝ)-x < ↑(R-j-1)+1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ R-j), Nat.cast_one, Nat.cast_sub hj.le]
    constructor <;> linarith
  have hs : (R:ℝ)-y < R-x := by linarith
  rw [grad,grad]
  apply (div_lt_div_iff_of_pos_right (loss_pos hn)).mpr
  apply sub_lt_sub
  · exact mul_lt_mul (slope_falls hl hu hxy) (increasing_loss hy.le hs).le
      (loss_pos hy) (slope_bounds hl (hxy.trans hu)).1.le
  rw [mul_comm (loss x), mul_comm (loss y)]
  exact mul_lt_mul (slope_falls hf.1 hf.2 hs) (increasing_loss hx.le hxy).le
    (loss_pos hx) (slope_bounds hf.1 (hs.trans hf.2)).1.le

theorem jump (hj : j+1 < R) :
    grad R j (j+1:ℝ) < grad R (j+1) (j+1:ℝ) := by
  have hr : (j:ℝ)+1 < R := by exact_mod_cast hj
  have ht : 0 < (R:ℝ)-(j+1) := sub_pos.mpr hr
  have hv := (Nat.cast_sub (show 1 ≤ R-j by omega) : (↑(R-j-1):ℝ) = _)
  rw [Nat.cast_sub (by omega : j ≤ R), Nat.cast_one] at hv
  have h : (↑(R-(j+1)-1):ℝ)+1 = R-(j+1:ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ R-(j+1)), Nat.cast_one,
      Nat.cast_sub hj.le, Nat.cast_succ]; ring
  rw [grad, grad, Poisson.slope, Poisson.slope, Poisson.slope, Poisson.slope,
    h, sub_self, sub_self, zero_mul, zero_mul, zero_mul, mul_zero, zero_sub, sub_zero,
    hv, Nat.cast_succ]
  have hh : (0:ℝ) < R := by linarith
  apply (div_lt_div_iff_of_pos_right (loss_pos hh)).mpr
  refine lt_of_le_of_lt (neg_nonpos.mpr (mul_nonneg (loss_nn (by positivity)) ?_))
    (mul_pos (mul_pos (by linarith) (mass_pos (by positivity) _)) (loss_pos ht))
  exact mul_nonneg (by linarith) (mass_nonneg ht.le _)

end PolylogExtractors.Bin

end

/-! ## One-sided contact of the finite pieces at an optimum -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {a : ℝ} {z : Fin J → ℝ} {m n : ℕ}

theorem marginal_le (h : Best (binLoss R) a z) {i j : Fin J} (hij : i ≠ j)
    (hm : m < R) (hn : n < R)
    (hi : ↑m < z i) (hi' : z i ≤ ↑m + 1) (hj : ↑n ≤ z j) (hj' : z j < ↑n + 1) :
    grad R n (z j) ≤ grad R m (z i) := by
  let f := fun t : ℝ => branch R m (z i - t) + branch R n (z j + t)
  have hd : HasDerivAt f (grad R m (z i) * (-1) + grad R n (z j) * 1) 0 := by
    have h₁ := (derivative hm (show ↑m ≤ z i - 0 by simpa using hi.le)
      (by simpa using hi')).comp (0:ℝ) ((hasDerivAt_id' 0).const_sub (z i))
    have h₂ := (derivative hn (show ↑n ≤ z j + 0 by simpa using hj)
      (by simpa using hj'.le)).comp (0:ℝ) ((hasDerivAt_id' 0).const_add (z j))
    simpa only [f, sub_zero, add_zero, Function.comp_def] using h₁.fun_add h₂
  have hp := lt_min (sub_pos.mpr hi) (sub_pos.mpr hj')
  have hu : ∀ t, 0 < t → t < min (z i - ↑m) (↑n + 1 - z j) → f t ≤ f 0 := by
    intro t ht ht'
    obtain ⟨hu,hv⟩ := lt_min_iff.mp ht'
    have he := exchange h hij ht.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [formula hm (show ↑m ≤ z i - t by linarith) (by linarith),
      formula hn (show ↑n ≤ z j + t by linarith) (by linarith),
      formula hm hi.le hi', formula hn hj hj'.le] at he
    simpa only [f, sub_zero, add_zero] using he
  linarith only [Poisson.right_deriv hd hp hu]

end PolylogExtractors.Bin

end

/-! ## A unit spread excludes every integer mean at an optimum -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {z : Fin J → ℝ} {m : ℕ}

private theorem strict_band {a : ℝ} (h : Feasible a z) (w : ∀ i j, z i ≤ z j + 1)
    (i : Fin J) : a-1 < z i ∧ z i < a+1 := by
  constructor
  · by_contra! he
    obtain ⟨j,hj⟩ := exists_above h (show z i < a by linarith)
    linarith [w j i]
  by_contra! he
  obtain ⟨j,hj⟩ := exists_below h (show a < z i by linarith)
  linarith [w i j]

theorem room (hJ : 2 ≤ J) (hr : J*(m+1:ℝ) ≤ R) : m+1 < R := by
  have h : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have h₁ := (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ m+1)).trans hr
  have he : (m:ℝ)+1 < R := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast he

theorem no_center (h : Best (binLoss R) (m+1:ℝ) z) (hJ : 2 ≤ J)
    (hr : J*(m+1:ℝ) ≤ R) (i : Fin J) : z i ≠ (m:ℝ)+1 := by
  intro hi
  have : Nontrivial (Fin J) := Fin.nontrivial_iff_two_le.mpr hJ
  obtain ⟨j,hj⟩ := exists_ne i
  have hv := strict_band h.1 (width h hr) j
  rw [add_sub_cancel_right] at hv
  have hu := room hJ hr
  have hl : m < R := by omega
  have hleft : (m:ℝ) < z i := by linarith
  have hright : (↑(m+1):ℝ) ≤ z i := by simpa using hi.ge
  have hup : z i < (↑(m+1):ℝ)+1 := by push_cast; linarith
  have hbad := jump hu
  rcases lt_trichotomy (z j) (m+1:ℝ) with hg|hg|hg
  · have a := marginal_le h hj.symm hl hl hleft hi.le hv.1.le hg
    have b := marginal_le h hj hl hu hv.1 hg.le hright hup
    rw [hi] at a b
    exact hbad.not_ge (b.trans a)
  · have b := marginal_le h hj hl hu hv.1 hg.le hright hup
    rw [hi,hg] at b
    exact hbad.not_ge b
  have ha : (↑(m+1):ℝ) < z j := by simpa using hg
  have hb : z j < (↑(m+1):ℝ)+1 := by simpa using hv.2
  have a := marginal_le h hj.symm hl hu hleft hi.le ha.le hb
  have b := marginal_le h hj hu hu ha hb.le hright hup
  rw [hi] at a b
  exact hbad.not_ge (b.trans a)

end PolylogExtractors.Bin

end

/-! ## The finite law on the two open intervals -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J m : ℕ} {x : ℝ} {z : Fin J → ℝ}

private theorem decline {j : ℕ} (hj : j < R) :
    StrictAntiOn (deriv (binLoss R)) (Set.Ioo (j:ℝ) (j+1)) := by
  intro x hx y hy hxy
  rw [(interior_derivative hj hy.1 hy.2).deriv,(interior_derivative hj hx.1 hx.2).deriv]
  exact grad_falls hj hx.1 hy.2 hxy

theorem best_of_value (hJ : 0 < J) (ha : 0 < x) (hz : Feasible x z)
    (he : binObjective R x z = phi R J x) : Best (binLoss R) x z := by
  refine ⟨hz,fun v hv => ?_⟩
  have ht := (le_phi (R := R) hv ha.le).trans he.ge
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < J*x)).mp ht

theorem finite_form (hl : 1 ≤ m) (hr : J*(m:ℝ) ≤ R) :
    Form (binLoss R) J m (phi R J m) := by
  intro hJ z hz he
  obtain _ | m := m
  · omega
  rw [Nat.cast_succ] at hr hz he ⊢
  have h := best_of_value (R := R) (by omega) (by positivity) hz he
  have hu := room hJ hr
  have hm : m < R := by omega
  have band := strict_band hz (width h hr)
  have off := no_center h hJ hr
  refine pair_of_stationarity (f := binLoss R) hJ hz band off ?_ ?_ ?_
  · have piece (i : Fin J) : ∃ j : ℕ, j < R ∧ (j:ℝ) < z i ∧ z i < (j:ℝ)+1 := by
      have b := band i
      rw [add_sub_cancel_right] at b
      rcases (off i).lt_or_gt with hi|hi
      · exact ⟨m,hm,b.1,hi⟩
      exact ⟨m+1,hu,by simpa using hi,by simpa using b.2⟩
    intro i j
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨u,hu,hi,hi'⟩ := piece i
    obtain ⟨v,hv,hj,hj'⟩ := piece j
    rw [(interior_derivative hu hi hi').deriv,(interior_derivative hv hj hj').deriv]
    exact le_antisymm (marginal_le h (Ne.symm hij) hv hu hj hj'.le hi.le hi')
      (marginal_le h hij hu hv hi hi'.le hj.le hj')
  · rw [add_sub_cancel_right]
    exact decline hm
  simpa only [Nat.cast_succ] using decline hu

end PolylogExtractors.Bin

end

/-! ## The derivative characterization in the limiting problem -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Filter Topology
variable {R J m : ℕ} {z : Fin J → ℝ}

theorem loss_deriv {x : ℝ} (hl : (m:ℝ) < x) (hu : x < (m:ℝ)+1) :
    deriv loss x = marginal x := by
  have eq : loss =ᶠ[𝓝 x] pieceFn m :=
    mem_of_superset (Ioo_mem_nhds hl hu) fun _ h => piece h.1.le h.2.le
  rw [eq.deriv_eq,(deriv_piece m x).deriv,marginal_piece hl.le hu]

private theorem loss_decline (j : ℕ) :
    StrictAntiOn (deriv loss) (Set.Ioo (j:ℝ) (j+1)) := by
  intro x hx y hy hxy
  rw [loss_deriv hx.1 hx.2,loss_deriv hy.1 hy.2]
  exact marginal_falls hx.1 hy.2 hxy

theorem limit_form (hm : 1 ≤ m) : Form loss J m (psi J m) := by
  intro hJ z hz he
  obtain _ | m := m
  · omega
  rw [Nat.cast_succ] at hz he ⊢
  have ha : (0:ℝ) < m+1 := by positivity
  have h := (optimum_iff (by omega) ha).mp (show Optimum (m+1:ℝ) z from ⟨hz,he⟩)
  refine pair_of_stationarity (f := loss) hJ hz (strict_band hz (Poisson.width h))
    (fun i => not_integer h hJ i m) ?_ ?_ ?_
  · have eq (i : Fin J) : deriv loss (z i) = marginal (z i) :=
      loss_deriv (above_floor h hJ (positive_alloc h hJ ha i)) (Nat.lt_floor_add_one _)
    intro i j
    rw [eq i,eq j,stationary h hJ ha i j]
  · rw [add_sub_cancel_right]
    exact loss_decline m
  simpa only [Nat.cast_succ] using loss_decline (m+1)

end PolylogExtractors.Bin

end

/-! ## The common replacement rule -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Filter Topology
variable {R J m : ℕ} {z : Fin J → ℝ}

theorem trim_limit (hJ : 0 < J) (hm : 1 ≤ m) : Trim loss J m (psi J m) := by
  have hp : (0:ℝ) < m := by positivity
  obtain ⟨z,hz⟩ := exists_optimum hJ hp
  intro b hb
  refine ⟨⟨z, hz.1, ?_⟩, fun _ => infinite_tail hJ hm hb⟩
  have h (i : Fin J) : ¬ b < z i := by
    have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith [near_mean ((optimum_iff hJ hp).mp hz) i]
  simp only [ite_eq_right (h _)]
  exact hz.2

theorem trim_finite (hm : 1 ≤ m) (hr : J*(m:ℝ) ≤ R) (h : 128*(m:ℝ) ≤ R) :
    Trim (binLoss R) J m (phi R J m) := by
  obtain ⟨z,hz,he⟩ := attain R J (Nat.cast_nonneg m)
  intro b hb
  refine ⟨⟨z, hz.1, ?_⟩, fun _ => finite_tail hm hb h⟩
  have hx (i : Fin J) : ¬ b < z i := by
    have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith [near hz hr i]
  simp only [ite_eq_right (hx _)]
  exact he.symm

end PolylogExtractors.Bin

end
