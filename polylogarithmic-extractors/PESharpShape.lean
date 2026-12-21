module

public import PEBorderCost
public import PERationals

public section
noncomputable section

/-! # One-sided derivatives by reflection of a Poisson piece -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

@[expose] def branch (R j : ℕ) (x : ℝ) :=
  pieceFn j x * pieceFn (R-j-1) (R-x) / loss R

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

theorem interior_eq (h : Best (binLoss R) a z) {i j : Fin J} (hm : m < R)
    (hi : ↑m < z i ∧ z i < ↑m + 1) (hj : ↑m < z j ∧ z j < ↑m + 1) :
    z i = z j := by
  rcases lt_trichotomy (z i) (z j) with hl|hl|hl
  · have hn : j ≠ i := by rintro rfl; exact lt_irrefl _ hl
    exact False.elim ((grad_falls hm hi.1 hj.2 hl).not_ge
      (marginal_le h hn hm hm hj.1 hj.2.le hi.1.le hi.2))
  · exact hl
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hl
  exact False.elim ((grad_falls hm hj.1 hi.2 hl).not_ge
    (marginal_le h hn hm hm hi.1 hi.2.le hj.1.le hj.2))

end PolylogExtractors.Bin

end

/-! ## A unit spread excludes every integer mean at an optimum -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {z : Fin J → ℝ} {m : ℕ}

theorem strict_band (h : Best (binLoss R) (m+1:ℝ) z) (hr : J*(m+1:ℝ) ≤ R)
    (i : Fin J) : (m:ℝ) < z i ∧ z i < m+1+1 := by
  constructor
  · by_contra! he
    obtain ⟨j,hj⟩ := exists_above h.1 (show z i < m+1 by linarith)
    linarith [width h hr j i]
  by_contra! he
  obtain ⟨j,hj⟩ := exists_below h.1 (show (m:ℝ)+1 < z i by linarith)
  linarith [width h hr i j]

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
  have hv := strict_band h hr j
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

/-! ## The two contact equations determine the means -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {m : ℕ}

@[expose] def Meeting (R : ℕ) (lam q x y : ℝ) : Prop :=
  lam - 1 < x ∧ x < lam ∧ lam < y ∧ y < lam + 1 ∧
  q*x + (1-q)*y = lam ∧ deriv (binLoss R) x = deriv (binLoss R) y

theorem decline (hj : j < R) (hl : (j:ℝ) < x) (hu : y < (j:ℝ)+1)
    (hxy : x < y) : deriv (binLoss R) y < deriv (binLoss R) x := by
  rw [(interior_derivative hj (hl.trans hxy) hu).deriv,
    (interior_derivative hj hl (hxy.trans hu)).deriv]
  exact grad_falls hj hl hu hxy

/-- Meeting R with two distinct levels forces a strictly interior fraction. -/
theorem proportion {a q x y : ℝ} (h : Meeting R a q x y) : 0 < q ∧ q < 1 := by
  obtain ⟨_,hx,hy,_,he,_⟩ := h
  constructor
  · by_contra! hq
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr (hx.trans hy).le)]
  by_contra! hq
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (hx.trans hy).le)]

private theorem ordered_contact {q x y x' y' : ℝ} (h : Meeting R (m+1:ℝ) q x y)
    (h' : Meeting R (m+1:ℝ) q x' y') (hr : m+1 < R) : x' ≤ x := by
  by_contra! hlt
  obtain ⟨hq,hq'⟩ := proportion h
  obtain ⟨hx,hx',hy,hy',he,hd⟩ := h
  obtain ⟨_,hx'',hy'',_,he',hd'⟩ := h'
  have hg := mul_lt_mul_of_pos_left hlt hq
  have hly : y' < y := by
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hq'.le)]
  have h1 := decline (by omega : m < R) (show (m:ℝ) < x by linarith) hx'' hlt
  have h2 := decline hr (show ↑(m+1) < y' by simpa using hy'')
    (show y < ↑(m+1) + 1 by simpa using hy') hly
  linarith

/-- Two stationary pairs with the same mixture weight coincide. -/
theorem contact_unique {q x y x' y' : ℝ} (h : Meeting R (m+1:ℝ) q x y)
    (h' : Meeting R (m+1:ℝ) q x' y') (hr : m+1 < R) : x' = x ∧ y' = y := by
  have hxx := le_antisymm (ordered_contact h h' hr) (ordered_contact h' h hr)
  subst x'
  refine ⟨rfl, mul_left_cancel₀ (sub_pos.mpr (proportion h).2).ne' ?_⟩
  exact add_left_cancel (h'.2.2.2.2.1.trans h.2.2.2.2.1.symm)

end PolylogExtractors.Bin

end

/-! ## Every finite maximizer has precisely two levels -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {z : Fin J → ℝ} {m : ℕ}

theorem best_of_value (hJ : 0 < J) (ha : 0 < x) (hz : Feasible x z)
    (he : binObjective R x z = phi R J x) : Best (binLoss R) x z := by
  refine ⟨hz,fun v hv => ?_⟩
  have ht := (le_phi (R := R) hv ha.le).trans he.ge
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < J*x)).mp ht

theorem levels (hJ : 2 ≤ J) (hl : 1 ≤ m) (hr : J*(m:ℝ) ≤ R)
    (hz : Feasible m z) (he : binObjective R m z = phi R J m) :
    ∃ x y : ℝ, Set.range z = {x,y} ∧
      let q := (Nat.card {i // z i = x} : ℝ) / J
      Meeting R m q x y ∧ ∀ x' y' : ℝ, Meeting R m q x' y' → x' = x ∧ y' = y := by
  obtain _ | m := m
  · omega
  rw [Nat.cast_succ] at hr hz he ⊢
  have h := best_of_value (by omega) (by positivity) hz he
  have hu := room hJ hr
  have hm : m < R := by omega
  have both : (∃ i, z i < m+1) ∧ ∃ j, m+1 < z j := by
    let k : Fin J := ⟨0, by omega⟩
    rcases (no_center h hJ hr k).lt_or_gt with hv | hv
    · exact ⟨⟨k,hv⟩, exists_above hz hv⟩
    exact ⟨exists_below hz hv, ⟨k,hv⟩⟩
  obtain ⟨⟨i,hi⟩,j,hj⟩ := both
  have ha := (strict_band h hr i).1
  have hb := (strict_band h hr j).2
  have hc : (↑(m+1):ℝ) < z j := by simpa using hj
  have hd : z j < (↑(m+1):ℝ)+1 := by simpa using hb
  have hn : i ≠ j := by rintro rfl; linarith
  have hs : ∀ k, z k = z i ∨ z k = z j := by
    intro k
    have ht := strict_band h hr k
    rcases (no_center h hJ hr k).lt_or_gt with hk|hk
    · exact Or.inl (interior_eq h hm ⟨ht.1,hk⟩ ⟨ha,hi⟩)
    exact Or.inr (interior_eq h hu ⟨by simpa using hk, by simpa using ht.2⟩ ⟨hc,hd⟩)
  refine ⟨z i,z j,?_,?_⟩
  · ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k,rfl⟩
      exact hs k
    rintro (rfl|rfl)
    · exact ⟨i,rfl⟩
    exact ⟨j,rfl⟩
  have hg : deriv (binLoss R) (z i) = deriv (binLoss R) (z j) := by
    rw [(interior_derivative hm ha hi).deriv, (interior_derivative hu hc hd).deriv]
    exact le_antisymm (marginal_le h hn.symm hu hm hc hd.le ha.le hi)
      (marginal_le h hn hm hu ha hi.le hc.le hd)
  let q := (Nat.card {k // z k = z i} : ℝ) / J
  have ht : Meeting R (m+1:ℝ) q (z i) (z j) :=
    ⟨by linarith,hi,hj,hb,average (by omega) hz hs,hg⟩
  exact ⟨ht,fun _ _ ht' => contact_unique ht ht' hu⟩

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

theorem touch_iff {q x y : ℝ} (hm : 1 ≤ m) :
    Touch loss m q x y ↔ Contact m q x y := by
  obtain _|m := m
  · omega
  rw [Nat.cast_succ]
  unfold Touch Contact
  refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun h3 =>
    and_congr_right fun h4 => and_congr_right fun _ => ?_
  rw [loss_deriv (m:=m) (by linarith) h2,
    loss_deriv (m:=m+1) (by simpa using h3) (by simpa using h4)]

end PolylogExtractors.Bin

end

/-! ## The two adjacent levels and the common replacement rule -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Filter Topology
variable {R J m : ℕ} {z : Fin J → ℝ}

theorem limit_form (hm : 1 ≤ m) : Form loss J m (psi J m) := by
  intro hJ z hz he
  obtain ⟨x,y,hxy,h,u⟩ := Proofs.levels J m hJ hm z ⟨hz,he⟩
  exact ⟨x,y,hxy,(touch_iff hm).mpr h,fun x' y' h' => u x' y' ((touch_iff hm).mp h')⟩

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
