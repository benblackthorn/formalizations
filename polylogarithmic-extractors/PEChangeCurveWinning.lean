module

public import PEChangeCurveHull

public section
noncomputable section

/-! # Reduction of the Poisson shortfall to polynomials on successive cells -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

/-- For `a > 0` and `a*j ≤ z ≤ a*(j+1)`, multiplying by `exp (-z)` gives the mean of `pos
(z-a*K)` for `K ∼ Poisson(z)`. -/
@[expose] def cut (a : ℝ) (j : ℕ) (z : ℝ) :=
  ∑ i ∈ range (j+1), (z-a*i)*z^i/i.factorial

theorem cut_bound {j : ℕ} (p : 0 ≤ θ) (q : θ*a ≤ 1)
    (h : 0 ≤ z) (u : a*j ≤ z) (v : z ≤ a*(j+1))
    (m : cut a j z ≤ b * Real.exp z) : deficit θ z ≤ θ*b := by
  have w (i : ℕ) : pos (θ*z-i) ≤ θ * pos (z-a*i) := by
    rw [pos,pos,mul_max_of_nonneg _ _ p,mul_zero]
    apply max_le_max _ le_rfl
    linarith only [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg i)]
  have r : 0 ≤ a := nonneg_of_mul_nonneg_left (h.trans v) (by positivity)
  have d : Mean z (fun i => pos (z-a*i)) (Real.exp (-z)*cut a j z) := by
    rw [Mean,cut,mul_sum]
    rw [show (∑ i ∈ range (j+1), Real.exp (-z)*((z-a*i)*z^i/i.factorial)) =
          ∑ i ∈ range (j+1), pos (z-a*i)*pois z i from ?_]
    swap
    · apply sum_congr rfl
      intro i h
      have g : (i:ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp h)
      rw [pos,max_eq_left (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left g r).trans u)),pois]
      ring
    · apply hasSum_sum_of_ne_finset_zero
      intro i hi
      have g : (j:ℝ)+1 ≤ i := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hi))
      rw [pos,max_eq_right (sub_nonpos.mpr (v.trans (mul_le_mul_of_nonneg_left g r))),zero_mul]
  refine le_trans ((deficit_mean θ h).mono (d.scale θ) h w) (mul_le_mul_of_nonneg_left ?_ p)
  rw [Real.exp_neg,← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr m

/-- For `z ≥ a*j`, the polynomial times `exp (-z)` is at most `c`. -/
@[expose] def cutAt (a : ℝ) (j : ℕ) (c : ℝ) :=
  ∀ z, a*j ≤ z → cut a j z ≤ c * Real.exp z

theorem cut_shift {j : ℕ} (d : ℕ) (ha : 0 ≤ H) (g : H ≤ Real.exp a)
    (e : 0 ≤ b)
    (q : ∀ x : ℝ, 0 ≤ x → cut a j (a*j+x) ≤
      b*H^j*(∑ i ∈ range d, x^i/i.factorial)) : cutAt a j b := by
  intro z u
  obtain ⟨x,h,rfl⟩ : ∃ x, 0 ≤ x ∧ z = a*j+x :=
    ⟨z-a*j,sub_nonneg.mpr u,by ring⟩
  rw [Real.exp_add,mul_comm a,Real.exp_natCast_mul,← mul_assoc,mul_comm (j:ℝ) a]
  exact (q x h).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha g _) e)
    (Real.sum_le_exp_of_nonneg h d) (by positivity) (by positivity))

theorem cut_base (a : ℝ) : cutAt a 0 (Real.exp (-1)) := by
  intro z _
  rw [← Real.exp_add]
  simpa [cut,add_comm,add_assoc] using Real.add_one_le_exp (-1+z)

end PolylogExtractors.ChangeCurve

end

/-! ## Rational certificates for the two initial cells -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem exp_low : (4.95:ℝ) ≤ Real.exp (8/5) := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [sum_range_succ,Nat.factorial]

theorem exp_high : (5.75:ℝ) ≤ Real.exp (7/4) := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [sum_range_succ,Nat.factorial]

theorem short_one : cutAt (8/5) 1 (2/5) := by
  apply cut_shift 4 (by norm_num) exp_low (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  linarith only [h,sq_nonneg (x-0.84),mul_nonneg h (sq_nonneg (x-0.75))]

theorem long_one : cutAt (7/4) 1 (4/11) := by
  apply cut_shift 4 (by norm_num) exp_high (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  linarith only [h,sq_nonneg (x-0.76),mul_nonneg h (sq_nonneg (x-0.75))]

theorem short_two : cutAt (8/5) 2 (2/5) := by
  apply cut_shift 4 (by norm_num) exp_low (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  linarith only [h,sq_nonneg (x-1),pow_nonneg h 3]

theorem long_two : cutAt (7/4) 2 (4/11) := by
  apply cut_shift 4 (by norm_num) exp_high (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  linarith only [h,sq_nonneg (x-1),pow_nonneg h 3]

end PolylogExtractors.ChangeCurve

end

/-! ## Middle cells shared by both fractions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem middle_3 : cutAt (8/5) 3 (4/11) := by
  apply cut_shift 5 (by norm_num) exp_low (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  linarith only [h,sq_nonneg (x-0.5),pow_nonneg h 3,pow_nonneg h 4]

theorem middle_4 : cutAt (8/5) 4 (4/11) := by
  apply cut_shift 6 (by norm_num) exp_low (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem middle_5 : cutAt (8/5) 5 (4/11) := by
  apply cut_shift 7 (by norm_num) exp_low (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  rw [← sub_nonneg]
  ring_nf
  positivity

end PolylogExtractors.ChangeCurve

end

/-! ## The two remaining cells before the exponential estimate -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem middle_6 : cutAt (8/5) 6 (4/11) := by
  apply cut_shift 8 (by norm_num) exp_low (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem middle_7 : cutAt (8/5) 7 (4/11) := by
  apply cut_shift 9 (by norm_num) exp_low (by norm_num)
  intro x h
  norm_num [cut,sum_range_succ,Nat.factorial]
  rw [← sub_nonneg]
  ring_nf
  positivity

end PolylogExtractors.ChangeCurve

end

/-! ## A single exponential tail estimate for both image fractions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

private theorem exp_decay (h : 64/5 ≤ z) :
    (16/7)*Real.exp (z*(7/16+Real.exp (-(7/10))-1)) ≤ 1 := by
  have t := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 6
  have r := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 83/100) 6
  norm_num [sum_range_succ, Nat.factorial] at t r
  have u : Real.exp (-(7/10)) ≤ 497/1000 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have m : z*(7/16+Real.exp (-(7/10))-1) ≤ -(83/100) := by
    linarith only [h,mul_le_mul_of_nonneg_left u (show 0 ≤ z by linarith only [h])]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr m) (by norm_num))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith

theorem deficit_tail (h : 64/5 ≤ z) (p : 0 ≤ θ) (q : θ ≤ 5/8) :
    deficit θ z ≤ θ*Real.exp (-1) := by
  have v : 0 ≤ z := by linarith only [h]
  let d := Real.exp ((7/16-7/10)*z-1)
  have r := (Mean.mgf z (-(7/10))).scale (θ*(16/7)*d)
  refine le_trans ((deficit_mean θ v).mono r v ?_) ?_
  · intro i
    dsimp [d]
    rw [mul_assoc (θ*(16/7)),← Real.exp_add]
    apply max_le _ (by positivity)
    have w := Real.add_one_le_exp ((7/16-7/10)*z-1 + -(7/10)*((i:ℝ)-z))
    linarith only [mul_le_mul_of_nonneg_left w p,
      mul_le_mul_of_nonneg_right q (Nat.cast_nonneg i)]
  · dsimp [d]
    rw [mul_assoc (θ*(16/7)),← Real.exp_add]
    convert mul_le_mul_of_nonneg_left (exp_decay h) (mul_nonneg p (Real.exp_pos (-1)).le) using 1
    · rw [show (7/16-7/10)*z-1+z*(Real.exp (-(7/10))-1- -(7/10)) =
        -1 + z*(7/16+Real.exp (-(7/10))-1) by ring,Real.exp_add]
      ring
    · rw [mul_one]

end PolylogExtractors.ChangeCurve

end

/-! ## Uniform shortfall bounds for the half-error rule -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem on_cut {j : ℕ} (m : cutAt a j b) (h : 0 ≤ z) (p : 0 ≤ θ) (q : θ*a ≤ 1)
    (u : a*j ≤ z) (v : z ≤ a*(j+1)) : deficit θ z ≤ θ*b :=
  cut_bound p q h u v (m _ u)

private theorem middle (p : 0 ≤ θ) (q : θ ≤ 5/8)
    (u : 24/5 ≤ z) (h : z ≤ 64/5) : deficit θ z ≤ θ*(4/11) := by
  have v : 0 ≤ z := le_trans (by norm_num) u
  have b : θ*(8/5) ≤ 1 := by linarith
  rcases le_total z (32/5) with w|w
  · apply on_cut middle_3 v p b <;> norm_num <;> assumption
  rcases le_total z 8 with w'|w'
  · apply on_cut middle_4 v p b <;> norm_num <;> assumption
  rcases le_total z (48/5) with r|r
  · apply on_cut middle_5 v p b <;> norm_num <;> assumption
  rcases le_total z (56/5) with s|s
  · apply on_cut middle_6 v p b <;> norm_num <;> assumption
  apply on_cut middle_7 v p b <;> norm_num <;> assumption

private theorem exp_range : 4/11 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 2/5 := by
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]

theorem deficit_large_half (p : 0 ≤ θ) (q : θ ≤ 5/8)
    (u : 24/5 ≤ z) : deficit θ z ≤ θ*Real.exp (-1) := by
  rcases le_total z (64/5) with h|h
  · exact (middle p q u h).trans (mul_le_mul_of_nonneg_left exp_range.1 p)
  · exact deficit_tail h p q

theorem deficit_small (p : 0 ≤ θ) (q : θ ≤ 4/7)
    (h : 0 ≤ z) : deficit θ z ≤ θ*Real.exp (-1) := by
  have b : θ*(7/4) ≤ 1 := by linarith
  rcases le_total z (7/4) with r|r
  · apply on_cut (cut_base (7/4)) h p b <;> norm_num <;> assumption
  rcases le_total z (24/5) with u|u
  · apply le_trans _ (mul_le_mul_of_nonneg_left exp_range.1 p)
    rcases le_total z (7/2) with d|d
    · apply on_cut long_one h p b <;> norm_num <;> assumption
    · exact on_cut long_two h p b (le_trans (by norm_num) d) (u.trans (by norm_num))
  exact deficit_large_half p (q.trans (by norm_num)) u

theorem deficit_five (p : 0 ≤ θ) (q : θ ≤ 5/8)
    (h : 0 ≤ z) : deficit θ z ≤ θ*(2/5) := by
  have b : θ*(8/5) ≤ 1 := by linarith
  rcases le_total z (8/5) with r|r
  · apply le_trans _ (mul_le_mul_of_nonneg_left exp_range.2 p)
    apply on_cut (cut_base (8/5)) h p b <;> norm_num <;> assumption
  rcases le_total z (16/5) with d|d
  · apply on_cut short_one h p b <;> norm_num <;> assumption
  rcases le_total z (24/5) with u|u
  · apply on_cut short_two h p b <;> norm_num <;> assumption
  exact (deficit_large_half p q u).trans (mul_le_mul_of_nonneg_left exp_range.2 p)

end PolylogExtractors.ChangeCurve

end

/-! ## A sufficient test and a winning fraction for large residues -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem hull_uniform (v : 0 ≤ μ) (e : ∀ z, 0 ≤ z → deficit θ z ≤ b) :
    hull θ μ ≤ b := by
  refine csSup_le ⟨0,values_zero θ v⟩ ?_
  rintro _ ⟨w,x,y,l,u,g,h,_,rfl⟩
  linarith only [mul_le_mul_of_nonneg_left (e x g) l,
    mul_le_mul_of_nonneg_left (e y h) (sub_nonneg.mpr u)]

theorem winning (k : 0 < Λ) (p : 0 < θ) (q : θ ≤ 1)
    (e : ∀ z, 0 ≤ z → deficit θ z ≤ θ*b)
    (r : θ*b*(2*θ)^(t+1) < (θ-1/2)*Λ) :
    limitValue t (Λ/2^(t+1)) < 1/2 := by
  apply lt_of_le_of_lt (inf_le t (by positivity) p q)
  unfold cost
  dsimp only
  rw [show Λ/2^(t+1)/θ^(t+1) = Λ/(2*θ)^(t+1) by rw [mul_pow]; field_simp]
  have h : 0 < Λ/(2*θ)^(t+1) := by positivity
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ h]
  apply lt_of_le_of_lt (hull_uniform h.le e)
  rw [show (1:ℝ)/2-(1-θ) = θ-1/2 by ring,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  exact r

theorem exp_stationary (s : ℕ) :
    (1+1/((s:ℝ)+1))^(s+1) < Real.exp 1 := by
  let z : ℝ := 1/((s:ℝ)+1)
  have p : 0 < z := by unfold z; positivity
  have h := Real.add_one_lt_exp p.ne'
  have e := pow_lt_pow_left₀ h (by linarith) (Nat.succ_ne_zero s)
  rw [← Real.exp_natCast_mul, Nat.cast_succ] at e
  have f : ((s:ℝ)+1)*z = 1 := mul_div_cancel₀ _ (by positivity)
  rw [f,add_comm] at e
  exact e

theorem winning_large {s : ℕ} (r : 6 ≤ s) (e : t ≤ s)
    (h : (s:ℝ)+2 ≤ Λ) : limitValue t (Λ/2^(t+1)) < 1/2 := by
  let θ : ℝ := (1+1/((s:ℝ)+1))/2
  have f : 6 ≤ (s:ℝ) := by exact_mod_cast r
  have p : 0 < θ := by unfold θ; positivity
  have q : θ ≤ 4/7 := by unfold θ; field_simp; linarith
  have d : 1 < 2*θ := by unfold θ; field_simp; linarith
  apply winning (by linarith) p (by linarith) (fun _ => deficit_small p.le q)
  have g : (2*θ)^(t+1) < Real.exp 1 := by
    apply lt_of_le_of_lt (pow_le_pow_right₀ d.le (Nat.add_le_add_right e 1))
    unfold θ
    rw [mul_div_cancel₀ _ (by norm_num)]
    exact exp_stationary s
  have u : θ = (θ-1/2)*((s:ℝ)+2) := by unfold θ; field_simp; ring
  rw [Real.exp_neg,mul_assoc,← div_eq_inv_mul]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left ((div_lt_one (Real.exp_pos _)).mpr g) p)
  rw [mul_one]
  exact u.le.trans (mul_le_mul_of_nonneg_left h (by linarith))

end PolylogExtractors.ChangeCurve

end
