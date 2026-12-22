module

public import PEChangeCostPrice

public section
noncomputable section

/-! # One line of the seed pays for the staggered reads -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
open JointCells
variable {A C W V N L B R J k n m : ℕ}

namespace Account
variable (p : Plan)

theorem read_price (h : R*103 ≤ p.C₁) :
    R*(p.u+3)*readRatio (p.u+3) (p.m-3*p.u) ≤ p.d := by
  have hb := p.basic
  have he : p.u = 100*p.B := rfl
  have hh : readRatio (p.u+3) (p.m-3*p.u) ≤ p.J := by
    refine Nat.add_le_add le_rfl (Nat.clog_mono_right 2 (max_le (le_trans
      (by decide : 1 ≤ (2:ℕ)) (Nat.le_add_right _ ((p.m+p.B-1)/p.B))) ?_))
    by_cases hz : 3*p.u ≤ p.m
    · have h₁ : p.m-3*p.u+(p.u+3)-1 ≤ p.m+p.B-1 := by omega
      refine le_trans (Nat.div_le_div_right h₁) ?_
      refine le_trans (Nat.div_le_div_left (by omega : p.B ≤ p.u+3) (by omega)) ?_
      exact Nat.le_add_left _ _
    · rw [Nat.sub_eq_zero_of_le (by omega : p.m ≤ 3*p.u),zero_add,Nat.div_eq_of_lt (by omega)]
      exact Nat.zero_le _
  have hu : p.u+3 ≤ 103*p.B := by omega
  have hw : R*(p.u+3) ≤ p.C₁*p.B := by
    refine (Nat.mul_le_mul_left _ hu).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  exact Nat.mul_le_mul hw hh

theorem room (A J : ℕ) (hr : 1 ≤ rate A p.v)
    (h : constant A J*p.d*weight (p.t+1) (rate A p.v) ≤ p.m) :
    1000*p.a₀ ≤ p.m := by
  have hx := (many (Nat.succ_pos p.t) hr).1
  have h₁ : 32000 ≤ constant A J := Nat.le_add_right _ _
  refine le_trans ?_ h
  calc
    _ = 32000*p.d*(p.t+1) := by unfold Plan.a₀ Plan.e; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) hx

end Account

end PolylogExtractors.JointChanges

end

/-! ## All hypothesis costs for the two changed-evaluation constructions -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
open JointCells
variable {A : ℕ}

open Account

theorem adequate (J R : ℕ) :
    ∃ C C₁ : ℕ, 1 ≤ C ∧ 1 ≤ C₁ ∧ ∀ (v : ListCase) (mode : Mode),
      Valid A C v →
      let p : Plan := ⟨v,mode,C₁⟩
      p.Setup ∧ sufficient A p.n (p.m/4) p.ρ (J * p.need.price) ∧
      R*(p.u+3)*readRatio (p.u+3) (p.m-3*p.u) ≤ p.d := by
  let C₁ := 1200+R*103
  let C := constant A J*C₁
  have hc : 1 ≤ C := by change 0 < C; unfold C C₁ constant; positivity
  refine ⟨16*reserve C,C₁,
    by change 0 < 16*reserve C; unfold reserve; positivity,
    by unfold C₁; omega,?_⟩
  intro v mode hv
  let p : Plan := ⟨v,mode,C₁⟩
  have hc₁ : 1200 ≤ p.C₁ := Nat.le_add_right _ _
  have hh : 1 ≤ rate A v := rate_pos hv.1 hv.2.1 _
  obtain ⟨ht,hf,hb⟩ := budget p hc hv
  have he : constant A J*p.d*weight (p.t+1) (rate A p.v) ≤ p.m := by
    refine le_trans (le_of_eq ?_) hb
    dsimp only [Plan.d,p,C]
    ring
  obtain ⟨hn,hk,hkn,ha,hc₂,_⟩ := hv
  have ham : p.v.n ≤ p.n := (Disclosure.ambient_bounds p.mode p.v.n).1
  have H : p.Setup := ⟨hn,hkn,hc₂,ha,ht.trans ham,(dimensions p hc₁).1,room p A J hh he⟩
  have hm : 8 ≤ p.m := by
    have := H.ordered
    have := p.basic
    omega
  refine ⟨H,?_,read_price p (Nat.le_add_left _ _)⟩
  exact Bill.quarter (ambient p) hm le_rfl (infer hk (by omega : 1 ≤ p.m) hf
    ((fold p hc₁ A J).trans he))

end PolylogExtractors.JointChanges

end

/-! ## Positivity of the binomial masses -/

section

open Classical

namespace PolylogExtractors

namespace Sampling

open Real Finset Poisson

variable {N R s i j : ℕ}

variable {n l : ℕ} {f : ℝ}

/-- Positivity on the full support. -/
theorem bin_pos (hf : 0 < f) (hf' : f < 1) (hi : i ≤ n) : 0 < bin n f i := by
  have hc := Nat.choose_pos hi
  have hp := sub_pos.mpr hf'
  unfold bin
  positivity

end Sampling
end PolylogExtractors

end

/-! ## Guarantees at the required accuracy for every observation level -/

section

open Classical Finset

namespace PolylogExtractors.Highest
variable {n k l m u ρ : ℕ}

theorem secure.mono {p : Context} {mode : Mode} {ε δ : ℝ}
    {F : Word p.n × Word p.n → Word m} (h : secure p mode ε F) (hε : ε ≤ δ) :
    secure p mode δ F := by
  intro μ ν A u v a
  specialize h μ ν A u v a
  cases mode
  · exact le_trans h hε
  · exact ⟨h.1.trans hε,fun e => (h.2 e).trans hε⟩

end PolylogExtractors.Highest

end

/-! ## Attainment for the dyadic finite profiles -/

section

open Classical Finset

namespace PolylogExtractors

/-- For `u ≤ q` the binomial optimum admits cell means at most `2^r + 1`. -/
@[expose] def BinOpt : Prop :=
  ∀ {u q r : ℕ}, u ≤ q → ∃ z : Fin (2^u) → ℝ, Feasible ((2:ℝ)^r) z ∧
    (∀ i, z i ≤ (2:ℝ)^r + 1) ∧
    phi (2^(q+r)) (2^u) ((2:ℝ)^r) = binObjective (2^(q+r)) ((2:ℝ)^r) z

end PolylogExtractors

end

/-! ## Shortfall at an arbitrary real binomial mean -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

private theorem step (hi : i < R) (f : ℝ) :
    (i+1:ℝ) * (1-f) * bin R f (i+1) = ((R:ℝ)-i) * f * bin R f i := by
  unfold bin
  rw [show R-i = R-(i+1)+1 by omega, pow_succ f, pow_succ (1-f)]
  linear_combination f^(i+1) * (1-f)^(R-(i+1)+1) * choose_rec R i

theorem telescope (hj : j ≤ R) (hl : (j:ℝ) ≤ x) (f : ℝ) (hf : R*f = x) :
    ∑ i ∈ range (j+1), pos (x-i) * bin R f i = (R-j:ℝ) * f * bin R f j := by
  induction j with
  | zero => simp [pos, max_eq_left (show 0 ≤ x by simpa using hl), hf]
  | succ j ih =>
    rw [Nat.cast_succ] at hl
    rw [sum_range_succ, ih (by omega) (by linarith), Nat.cast_succ, pos,
      max_eq_left (by linarith), ← hf]
    linear_combination -step hj f

theorem shortfall (hR : 0 < R) (hj : j ≤ R) (hl : (j:ℝ) ≤ x) (hu : x ≤ (j:ℝ)+1) :
    binLoss R x = (R-j:ℝ) * (x/R) * bin R (x/R) j := by
  rw [binLoss, ← telescope hj hl (x/R) (by field_simp)]
  symm
  apply sum_subset (range_mono (by omega : j + 1 ≤ R + 1))
  intro i _ hi
  have he : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.le_of_not_gt (mt mem_range.mpr hi)
  rw [pos, max_eq_right (sub_nonpos.mpr (hu.trans he)), zero_mul]

end PolylogExtractors.Bin

end

/-! ## Conditioning two independent Poisson counts on their total -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

theorem masses (hR : 0 < R) (hj : j ≤ R) (x : ℝ) :
    bin R (x/R) j * pois R R = pois x j * pois (R-x) (R-j) := by
  have h : (R:ℝ) ≠ 0 := by positivity
  have hc : (R.choose j:ℝ) * j.factorial * (R-j).factorial = R.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hp : (R:ℝ)^R = (R:ℝ)^j * (R:ℝ)^(R-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have he : exp (-(R:ℝ)) = exp (-x) * exp (-(R-x)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [bin, show 1 - x/R = (R-x)/R by rw [sub_div, div_self h], div_pow, div_pow,
    pois, pois, pois, hp, he]
  field_simp
  rw [← hc]
  ring

theorem reflected (hj : j ≤ R) (hl : (j:ℝ) ≤ x) (hu : x ≤ (j:ℝ)+1)
    (h : x ≤ R) : loss (R-x) = (R-j:ℝ) * pois (R-x) (R-j) := by
  have ht : (↑(R-j) : ℝ) = R-j := Nat.cast_sub hj
  rw [← ht]
  generalize R-j = m at ht ⊢
  cases m with
  | zero =>
    have he : (R:ℝ)-x = 0 := by push_cast at ht; linarith
    rw [he, loss_zero, Nat.cast_zero, zero_mul]
  | succ k =>
    rw [Nat.cast_succ] at ht
    rw [Nat.cast_succ, mass_rec, piece (j := k) (by linarith) (by linarith)]

theorem product (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R) :
    binLoss R x = loss x * loss (R-x) / loss R := by
  let j := ⌊x⌋₊
  have hl : (j:ℝ) ≤ x := Nat.floor_le hx
  have hu : x ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hj : j ≤ R := by exact_mod_cast hl.trans hr
  apply (eq_div_iff (loss_pos (by positivity : (0:ℝ) < R)).ne').mpr
  rw [shortfall hR hj hl hu, reflected hj hl hu hr, piece hl hu,
    at_floor (Nat.cast_nonneg _), Nat.floor_natCast, mul_mul_mul_comm,
    masses hR hj]
  field_simp

end PolylogExtractors.Bin

end

/-! ## A product proof of decreasing unit increments -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

private theorem term {v w : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hv : 0 ≤ v) (hvw : v < w) :
    (loss (y+1) - loss y) * loss v < (loss (x+1) - loss x) * loss w := by
  have hp := sub_pos.mpr (increasing_loss (hx.trans hxy.le) (lt_add_one y))
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Poisson.falling hx hxy).le (loss_nn hv))
    (mul_lt_mul_of_pos_left (increasing_loss hv hvw) (hp.trans (Poisson.falling hx hxy)))

theorem decrease (hx : 0 ≤ x) (hxy : x < y) (hr : y+1 ≤ R) :
    binLoss R (y+1) - binLoss R y < binLoss R (x+1) - binLoss R x := by
  have hR : 0 < R := by exact_mod_cast (show (0:ℝ) < R by linarith)
  have hh : 0 ≤ (R:ℝ)-(y+1) := sub_nonneg.mpr hr
  have hl : (R:ℝ)-(y+1) < R-(x+1) := by linarith
  have h₁ := term hx hxy hh hl
  have h₂ := term hh hl hx hxy
  rw [show (R:ℝ)-(x+1)+1 = R-x by ring, show (R:ℝ)-(y+1)+1 = R-y by ring] at h₂
  rw [product hR (by linarith) hr, product hR (hx.trans hxy.le) (by linarith),
    product hR (by linarith) (by linarith), product hR hx (by linarith), ← sub_div, ← sub_div]
  exact (div_lt_div_iff_of_pos_right (loss_pos (by positivity : (0:ℝ) < R))).2
    (by linarith only [h₁,h₂])

theorem continuous (R : ℕ) : Continuous (binLoss R) := by
  unfold binLoss pos bin
  fun_prop

theorem bounded {z : Fin J → ℝ} {a : ℝ} (h : Feasible a z) (hr : J*a ≤ R)
    (i : Fin J) : z i ≤ R :=
  le_trans (single_le_sum (s := univ) (f := z) (fun j _ => h.1 j) (mem_univ i))
    (h.2.le.trans hr)

end PolylogExtractors.Bin

end

/-! ## Finite optimum and the one-unit localization -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {z : Fin J → ℝ} {a : ℝ}

theorem width (h : Best (binLoss R) a z) (hr : J*a ≤ R)
    (i j : Fin J) : z i ≤ z j + 1 := by
  by_contra! bad
  have hi := h.1.1 j
  have hh := decrease hi (show z j < z i - 1 by linarith)
    (by rw [sub_add_cancel]; exact bounded h.1 hr i)
  rw [sub_add_cancel] at hh
  have hn : i ≠ j := by rintro rfl; linarith
  linarith only [hh, exchange h hn zero_le_one (by linarith : 1 ≤ z i)]

theorem near (h : Best (binLoss R) a z) (hr : J*a ≤ R)
    (i : Fin J) : z i ≤ a + 1 := by
  rcases le_or_gt (z i) a with hi|hi
  · linarith
  obtain ⟨j,hj⟩ := exists_below h.1 hi
  exact (width h hr i j).trans (by linarith)

theorem value (h : Best (binLoss R) a z) (ha : 0 ≤ a) :
    phi R J a = binObjective R a z := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, h.1, rfl⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact div_le_div_of_nonneg_right (h.2 u hu) (by positivity)

theorem attain (R J : ℕ) (ha : 0 ≤ a) :
    ∃ z : Fin J → ℝ, Best (binLoss R) a z ∧ phi R J a = binObjective R a z := by
  obtain ⟨z,hz⟩ := exists_best (continuous R).continuousOn J ha
  exact ⟨z,hz,value hz ha⟩

theorem le_phi (h : Feasible a z) (ha : 0 ≤ a) : binObjective R a z ≤ phi R J a := by
  obtain ⟨w,hw,he⟩ := attain R J ha
  rw [he]
  exact div_le_div_of_nonneg_right (hw.2 z h) (by positivity)

theorem optimal : BinOpt := by
  intro u q r hu
  obtain ⟨z,hz,he⟩ := attain (2^(q+r)) (2^u) (by positivity : (0:ℝ) ≤ 2^r)
  refine ⟨z, hz.1, near hz ?_, he⟩
  push_cast
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hu) (by positivity)

end PolylogExtractors.Bin

end
