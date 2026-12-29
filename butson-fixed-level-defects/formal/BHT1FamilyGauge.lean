module

public import BHT1DiagonalRanks
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Order.OrderClosed


public section

/- The same denominator D^r normalizes both ranks within one family.
   Subtract the gauge at the order n^r, not at the phase dimension. -/
namespace Butson.TensorScale

open Filter
open scoped Topology

/-- Exponent contributed by a Gaussian integral in dimension `d`. -/
@[expose] noncomputable def half (d : ℕ) := (d : ℝ) / 2
/-- Half the difference of the joint and cyclic group dimensions. -/
@[expose] noncomputable def delta (c g : ℕ) := ((g : ℝ) - (c : ℝ)) / 2
/-- Unnormalized trace scale at the identity for a height-`r` tensor action. -/
@[expose] noncomputable def peak (D r : ℕ) := (D : ℝ)^r
/-- Dimension of row and column phase changes at order `n^r`. -/
@[expose] noncomputable def gauge (n r : ℕ) := 2 * (n : ℝ)^r - 1
/-- Remove the row and column phase dimensions from a full defect. -/
@[expose] noncomputable def cut (n : ℕ) (X : ℕ → ℝ) (r : ℕ) := X r - gauge n r

/-- Leading coefficient after division by the peak and multiplication by `r^(d/2)`. -/
@[expose] def Profile (D d : ℕ) (X : ℕ → ℝ) (A : ℝ) : Prop :=
  Law (half d) (fun r => X r / peak D r) A

private theorem gauge_law (n d : ℕ) (hn : 2 ≤ n) :
    Profile (n^2) d (gauge n) 0 := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have upper : Tendsto (fun r : ℕ => 2 * ((r : ℝ)^d / (n : ℝ)^r)) atTop (𝓝 0) := by
    simpa only [mul_zero,Nat.cast_pow] using
      (tendsto_pow_const_div_const_pow_of_one_lt d h).const_mul 2
  unfold Profile Law
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · exact Eventually.of_forall fun r =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _)
        (div_nonneg (by unfold gauge; linarith [one_le_pow₀ (n := r) h.le])
          (by unfold peak; positivity))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have p : 0 < (n : ℝ)^r := pow_pos (zero_lt_one.trans h) r
  have g : 0 ≤ gauge n r := by unfold gauge; linarith [one_le_pow₀ (n := r) h.le]
  have w : (r : ℝ)^half d ≤ (r : ℝ)^d := by
    have rp : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have dn : 0 ≤ (d : ℝ) := by positivity
    have e : half d ≤ (d : ℝ) := by unfold half; linarith
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le rp e
  have k : peak (n^2) r = ((n : ℝ)^r)^2 := by
    unfold peak
    rw [Nat.cast_pow,← pow_mul,Nat.mul_comm 2 r,pow_mul]
  have step : gauge n r / peak (n^2) r ≤ 2 / (n : ℝ)^r := by
    rw [k]
    have z : gauge n r ≤ 2 * (n : ℝ)^r := by unfold gauge; exact sub_le_self _ zero_le_one
    refine (div_le_div_of_nonneg_right z (sq_nonneg ((n : ℝ)^r))).trans_eq ?_
    apply (div_eq_iff (pow_pos p 2).ne').mpr
    rw [sq,← mul_assoc,div_mul_cancel₀ _ p.ne']
  calc
    _ ≤ (r : ℝ)^d * (2 / (n : ℝ)^r) :=
      mul_le_mul w step (div_nonneg g (by rw [k]; exact sq_nonneg _)) (by positivity)
    _ = _ := by ring

variable {D n c g : ℕ} {X Y : ℕ → ℝ} {A B : ℝ}

theorem Profile.cut_law (h : Profile D c X A) (hn : 2 ≤ n) (hd : D = n^2) :
    Profile D c (cut n X) A := by
  subst D
  have e := gauge_law n c hn
  unfold Profile Law at h e ⊢
  have t := h.sub e
  rw [sub_zero] at t
  refine t.congr' (Eventually.of_forall ?_)
  intro r
  change (r : ℝ)^half c * (X r / peak (n^2) r) -
    (r : ℝ)^half c * (gauge n r / peak (n^2) r) =
    (r : ℝ)^half c * ((X r - gauge n r) / peak (n^2) r)
  ring

theorem Profile.positive (h : Profile D c X A) (ha : 0 < A) (hd : 0 < D) :
    ∀ᶠ r in atTop, 0 < X r := by
  unfold Profile Law at h
  filter_upwards [h.eventually_const_lt ha] with r hr
  have p : 0 < peak D r := by unfold peak; positivity
  exact (div_pos_iff_of_pos_right p).mp
    (pos_of_mul_pos_right hr (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem Profile.coefficient (x : Profile D c X A) (y : Profile D g Y B)
    (ha : 0 < A) (hd : 0 < D) :
    Law (delta c g) (fun r => Y r / X r) (B/A) := by
  unfold Profile Law at x y
  unfold Law
  refine (y.div x ha.ne').congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have rp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  have p : 0 < peak D r := by unfold peak; positivity
  change ((r : ℝ)^half g * (Y r / peak D r)) /
    ((r : ℝ)^half c * (X r / peak D r)) = (r : ℝ)^delta c g * (Y r / X r)
  have e : delta c g = half g - half c := sub_div _ _ _
  rw [← div_mul_div_comm,div_div_div_cancel_right₀ p.ne',e,Real.rpow_sub rp]

/-- A common power law for the full and dephased rational shares. -/
structure Family (n c g : ℕ) (X Y : ℕ → ℝ) (b : ℝ) : Prop where
  /-- The leading coefficient is strictly positive. -/
  positive : 0 < b
  /-- Both real defects are positive for all sufficiently large heights. -/
  denominators : ∀ᶠ r in atTop, 0 < X r ∧ 0 < cut n X r
  /-- Leading coefficient of the full ratio at half the dimension difference. -/
  full : Law (delta c g) (fun r => Y r / X r) b
  /-- The same leading coefficient after subtracting the gauge from both defects. -/
  dephased : Law (delta c g) (fun r => cut n Y r / cut n X r) b

theorem family (hn : 2 ≤ n) (hd : D = n^2) (ha : 0 < A) (hb : 0 < B)
    (x : Profile D c X A) (y : Profile D g Y B) : Family n c g X Y (B/A) := by
  have pn : 0 < n := by omega
  have pd : 0 < D := by rw [hd]; exact pow_pos pn 2
  have x' := x.cut_law hn hd
  exact ⟨div_pos hb ha,(x.positive ha pd).and (x'.positive ha pd),
    x.coefficient y ha pd,x'.coefficient (y.cut_law hn hd) ha pd⟩

end Butson.TensorScale
