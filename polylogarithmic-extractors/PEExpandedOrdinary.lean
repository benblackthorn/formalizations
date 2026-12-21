module

public import PEExpandedPointCounts

public section
noncomputable section

/-! # Actual counts and the mass left after the cuts -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Membership in the retained sample, before checking the size of the row. -/
@[expose] def screen (q : Experiment) : q.Screen :=
  fun x a s => if q.admitted a s ∧ q.trim a (q.locate s (q.X x)) x then 1 else 0

/-- Untrimmed output histogram. -/
@[expose] def histogram (q : Experiment) := q.tally q.atom (fun _ _ _ => 1)

/-- The two counts set to zero outside the common set of live cells. -/
@[expose] def observed (q : Experiment) (z : q.Trial) :=
  if q.large z.1 then q.tally q.atom q.screen z else 0

/-- Predicted count on large rows, extended by zero to the other rows. -/
@[expose] def model (q : Experiment) (z : q.Trial) :=
  if q.large z.1 then q.forecast z else 0

theorem compared_free (q : Experiment) : q.tally q.free q.screen = q.forecast := by
  funext z
  obtain ⟨r,⟨s,c⟩⟩ := z
  simp only [tally,screen,free,forecast,prediction,W_sum,mul_sum,actual]
  by_cases e : q.admitted r.2 s
  · rw [ite_eq_left e]
    refine sum_congr rfl fun x _ => ?_
    by_cases b : q.hash s.val (q.X x) = c
    · rw [← b]
      simp only [locate,e,true_and,and_true]
      split_ifs <;> simp_all only [mul_zero,mul_one]
    simp [b]
  simp [e]

theorem counted_atom (q : Experiment) (r : q.Row) (s : q.Ω)
    (c : Word (q.l-q.p.width s.val)) (e : q.admitted r.2 s) :
    q.tally q.atom q.screen (r,⟨s,c⟩) = q.Z (r,⟨s,c⟩) := by
  rw [tally,Z,Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [atom,screen,e,true_and,eligible,hit_iff,seedAt]
  by_cases b : q.hash s.val (q.X x) = c
  · rw [← b]
    simp only [locate,and_true,true_and,← q.fitted]
    by_cases f : q.pull (q.G (q.main x r.1)) = s <;>
      by_cases t : q.trim r.2 ⟨s,q.hash s.val (q.X x)⟩ x <;> simp [f,t]
  simp [b]

theorem output_count (q : Experiment) (z : q.Trial) :
    q.observed z = if q.live z.1 z.2 then q.Z z else 0 := by
  obtain ⟨r,⟨s,c⟩⟩ := z
  have d : q.live r ⟨s,c⟩ ↔ q.large r ∧ q.admitted r.2 s :=
    ⟨fun w => ⟨w.2.1,w.1,w.2.2⟩,fun w => ⟨w.2.1,w.1,w.2.2⟩⟩
  simp only [observed,d]
  by_cases g : q.admitted r.2 s
  · simp only [q.counted_atom r s c g,g,and_true]
  simp [tally,screen,g]

theorem model_count (q : Experiment) (z : q.Trial) :
    q.model z = if q.live z.1 z.2 then q.prediction z else 0 := by
  have d : q.live z.1 z.2 ↔ q.large z.1 ∧ q.admitted z.1.2 z.2.1 :=
    ⟨fun w => ⟨w.2.1,w.1,w.2.2⟩,fun w => ⟨w.2.1,w.1,w.2.2⟩⟩
  simp only [model,forecast,d,ite_and]

theorem total_actual (q : Experiment) : avg q.histogram / q.lam = 1 := by
  simp only [histogram,tally_atom,Avg.const]

theorem dominated (q : Experiment) (z : q.Trial) :
    0 ≤ q.tally q.atom q.screen z ∧ q.tally q.atom q.screen z ≤ q.histogram z := by
  unfold histogram tally
  constructor
  · apply sum_nonneg
    intro x _
    unfold atom screen
    split_ifs <;> norm_num
  apply sum_le_sum
  intro x _
  unfold atom screen
  split_ifs <;> norm_num

theorem observed_le (q : Experiment) (z : q.Trial) : q.observed z ≤ q.histogram z := by
  rw [observed]
  split
  · exact (q.dominated z).2
  exact (q.dominated z).1.trans (q.dominated z).2

theorem model_le (q : Experiment) (z : q.Trial) : q.model z ≤ q.refcount z := by
  rw [model]
  split
  · exact q.forecast_le z
  exact q.refcount_nn _

theorem histogram_row (q : Experiment) (r : q.Row) :
    ∑ z, q.histogram (r,z) = q.N r := by
  rcases r with ⟨y,a⟩
  have u := q.tally_sum q.atom (fun _ _ _ => 1) y
    (fun b _ => if b = a then 1 else 0)
  simp only [mul_one,← sum_mul] at u
  rw [sum_eq_single_of_mem a (mem_univ _)
    (fun b _ hb => by simp only [ite_eq_right hb,mul_zero])] at u
  simpa [histogram,atom,counted] using u

theorem Good.observed_mass (h : q.Good) :
    1-23*q.p.δ ≤ avg q.observed / q.lam := by
  have e := h.replaced q.screen (by
    intro x a s
    unfold screen
    split <;> norm_num)
  rw [q.compared_free] at e
  have f := size_loss (q := q) (f := q.tally q.atom q.screen)
    (fun r => (sum_le_sum fun z _ => (q.dominated (r,z)).2).trans_eq (q.histogram_row r))
  rw [Avg.sub,sub_div] at f
  unfold observed
  linarith only [h.forecast_mass,f,(abs_le.mp e).1]

end PolylogExtractors.Expanded.Experiment

end

/-! ## From the surviving counts to the complete output law -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Centered surviving count in units of the global mean. -/
@[expose] def residual (q : Experiment) (z : q.Trial) :=
  (q.observed z-q.model z)/q.lam

/-- Missing fraction of the nominal output alphabet. -/
@[expose] def missing (q : Experiment) := 1-q.p.share q.extra

/-- The absolute difference summed over allowed outputs, before halving. -/
@[expose] def alphabetError (q : Experiment) :=
  avg (fun z => |q.histogram z/q.lam - q.p.share q.extra*q.v z.1|)

theorem residual_form (q : Experiment) (z : q.Trial) :
    q.residual z = Real.sqrt (q.v z.1)*q.U z/Real.sqrt q.lam := by
  rw [residual,output_count,model_count,U]
  split
  · next k =>
    have m : 0 < q.v z.1 := div_pos k.pos q.base_pos
    have l := q.lam_pos
    rw [q.relation,Real.sqrt_mul l.le,prediction]
    field_simp
    rw [Real.sq_sqrt l.le]
  simp

theorem Good.residual_mean (h : q.Good) : avg q.residual ≤ 22*q.p.δ := by
  have a := div_le_div_of_nonneg_right (Avg.mono q.observed_le) q.lam_pos.le
  rw [q.total_actual] at a
  have r : 1-22*q.p.δ ≤ avg q.model / q.lam := h.retained
  unfold residual
  simp only [Avg.div,Avg.sub,sub_div]
  linarith only [a,r]

theorem output_gap (q : Experiment) (z : q.Trial) :
    |q.histogram z/q.lam - q.p.share q.extra*q.v z.1| ≤
      |q.residual z + (q.missing+q.bias z.2.1)*q.v z.1| +
        ((q.histogram z - q.observed z)/q.lam +
          (q.refcount z-q.model z)/q.lam + |q.refcount z-q.adjusted z|/q.lam) := by
  have t := q.lam_pos
  have u : q.v z.1 = q.mean z.1/q.lam := by
    rw [relation,mul_div_cancel_left₀ _ t.ne']
  have e : q.histogram z/q.lam - q.p.share q.extra*q.v z.1 =
      q.residual z + (q.missing+q.bias z.2.1)*q.v z.1 +
        ((q.histogram z - q.observed z)/q.lam -
          (q.refcount z-q.model z)/q.lam + (q.refcount z-q.adjusted z)/q.lam) := by
    rw [residual,missing,adjusted,u]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl
    ((abs_add_le _ _).trans (add_le_add (le_trans (abs_sub _ _) ?_) ?_)))
  · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (q.observed_le _)) t.le),
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr (q.model_le _)) t.le)]
  rw [abs_div,abs_of_pos t]

theorem Good.full_error (h : q.Good) : q.alphabetError ≤
    avg (fun z => |q.residual z + (q.missing+q.bias z.2.1)*q.v z.1|) + 60*q.p.δ := by
  have r : 1-22*q.p.δ ≤ avg q.model / q.lam := h.retained
  apply (Avg.mono q.output_gap).trans
  simp only [Avg.add,Avg.div,Avg.sub,sub_div,q.total_actual,q.ref_mean]
  linarith only [h.reference_error,r,h.observed_mass]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Approximating the centered trial by integer counts -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem v_nn (q : Experiment) (r : q.Row) : 0 ≤ q.v r :=
  div_nonneg (q.N_nn _) q.base_pos.le

theorem residual_value (q : Experiment) (z : q.Trial) :
    q.observed z-q.model z = Real.sqrt (q.lam*q.v z.1)*q.U z := by
  rw [← q.relation,root_gap,output_count,model_count]
  by_cases h : q.live z.1 z.2
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (show q.enabled z.1 z.2.1 from h)]
    rfl
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right (show ¬q.enabled z.1 z.2.1 from h),sub_zero]

theorem observed_integral (q : Experiment) (z : q.Trial) :
    ∃ i : ℤ, (i:ℝ) = q.observed z := by
  rw [output_count]
  split
  · rw [Z]
    refine ⟨(Nat.card {x // q.eligible z x ∧ q.S (q.X x + q.Y z.1.1) = z.2.1.val} : ℕ),?_⟩
    simp
  exact ⟨0,by simp⟩

theorem Good.integral (h : q.Good) :
    avg (fun z => |q.observed z - ((1+q.bias z.2.1) * (q.lam*q.v z.1) +
      Real.sqrt (q.lam*q.v z.1)*q.U z)|) ≤ 100*q.lam*q.p.δ := by
  have m (z : q.Trial) :
      |q.observed z - ((1+q.bias z.2.1) * (q.lam*q.v z.1) +
        Real.sqrt (q.lam*q.v z.1)*q.U z)| ≤
      |q.refcount z-q.adjusted z| + (q.refcount z-q.model z) := by
    rw [← q.residual_value,← q.relation,← show q.adjusted z =
      (1+q.bias z.2.1) * q.mean z.1 from rfl]
    have g := abs_sub_le (q.adjusted z) (q.refcount z) (q.model z)
    rw [abs_sub_comm (q.adjusted z) (q.refcount z),
      abs_of_nonneg (sub_nonneg.mpr (q.model_le z))] at g
    exact le_trans (le_of_eq (by rw [← abs_neg]; congr 1; ring)) g
  apply (Avg.mono m).trans
  rw [Avg.add,Avg.sub]
  have g := (div_le_iff₀ q.lam_pos).mp h.reference_error
  have t := (le_div_iff₀ q.lam_pos).mp (show 1-22*q.p.δ ≤ avg q.model / q.lam from h.retained)
  have z := (div_eq_iff q.lam_pos.ne').mp q.ref_mean
  linarith only [g,t,z,mul_pos q.lam_pos q.p.precision]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Using the tilt at integral exponents -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Apply the last-bit estimate to the integer histogram of this experiment.
The bound keeps the slack needed for the final total variation estimate. -/
theorem Good.last_bound (h : q.Good) (bit : JointChanges.LastBit) (e : q.extra = false)
    (x : q.p.exactLength) (Z : q.Trial → ℤ) (hz : ∀ z, (Z z : ℝ) = q.observed z) :
    avg (fun z : q.Trial => |Real.sqrt (q.lam*q.v z.1)*q.U z/q.lam +
      q.bias z.2.1 * q.v z.1|) + 200*q.p.δ ≤ 2*q.p.eps := by
  have a : q.exponent = 2*q.p.b-2 := by
    unfold exactLength at x
    unfold exponent
    omega
  have t : q.p.τ q.extra = 1/2^(10*q.p.B) := ite_eq_left ⟨e,x⟩
  have w := h.lam_interval e
  rw [a] at w
  simp only [bias,t]
  refine bit (Y := q.Row) (S := q.Ω) (C := Word (q.l-q.p.d))
    q.p.B q.p.b h.scale.accuracy (by have := q.p.basic; omega)
    q.lam q.v (fun s => mark s.val) q.U Z w.1 w.2 q.v_nn q.normalized
    (fun s => mark_unit s.val) (h.balanced e) ?_ ?_ ?_
  · intro Q b
    simp only [← q.relation]
    exact (h.first Q b).trans (pow_le_of_le_one q.p.precision.le q.p.tiny
      (by decide : (3:ℕ) ≠ 0))
  · intro Q b
    have l (s : q.Ω) : (Nat.card q.Ω:ℝ)*q.prob s.val =
        1+1/2^(10*q.p.B)*mark s.val := by
      rw [h.base_prob e,t,h.name_count,show q.p.slots q.extra = 2^q.p.d by rw [e]; rfl,
        Nat.cast_pow,
        Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
    refine (h.second Q b).trans ?_
    simp only [l]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) q.p.precision.le)
  · have r := h.integral
    simp only [bias,t] at r
    simp only [hz]
    exact r

theorem Good.base_exact (h : q.Good) (bit : JointChanges.LastBit) (e : q.extra = false)
    (x : q.p.exactLength) : q.alphabetError + q.missing ≤ 2*q.p.eps := by
  have m : q.missing = 0 := by simp [missing,e,share]
  choose Z hz using q.observed_integral
  have z := h.last_bound bit e x Z hz
  have b := h.full_error
  simp only [residual,q.residual_value,m,zero_add] at b
  rw [m]
  linarith only [b,z,q.p.precision]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Recovering the second moment over the whole alphabet -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem Good.total_second (h : q.Good) :
    avg (fun z => q.U z^2) ≤ 1+4*q.p.δ := by
  have s := h.second (fun _ _ => 1) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  have t := q.target_density (fun _ => 1)
  simp only [one_mul,q.sum_prob] at t
  simp only [one_mul] at s
  apply s.trans
  rw [Avg.product]
  simp only [t,Avg.const,le_refl]

theorem Good.untilted (h : q.Good) (g : ∀ s, q.bias s = 0) :
    q.alphabetError ≤ avg (fun z => |q.residual z + q.missing*q.v z.1|) + 60*q.p.δ := by
  simpa only [g,add_zero] using h.full_error

theorem row_weight (q : Experiment) : avg (fun z : q.Trial => q.v z.1) = 1 := by
  rw [Avg.product]
  simp only [Avg.const,normalized]

theorem weighted_square (q : Experiment) (z : q.Trial) (g c : ℝ) :
    2*c*|q.residual z + g*q.v z.1| ≤
      q.U z^2/q.lam + 2*g*q.residual z + (g^2+c^2)*q.v z.1 := by
  let w := Real.sqrt (q.v z.1)
  let y := q.U z / Real.sqrt q.lam
  have n : 0 ≤ w := Real.sqrt_nonneg _
  have a : w^2 = q.v z.1 := Real.sq_sqrt (q.v_nn _)
  have b : y^2 = q.U z^2/q.lam := by
    unfold y
    rw [div_pow,Real.sq_sqrt q.lam_pos.le]
  have m : q.residual z = w*y := by rw [residual_form,mul_div_assoc]
  rw [m,← a,← b,show w*y+g*w^2 = w*(y+g*w) by ring,abs_mul,abs_of_nonneg n]
  have k := sq_nonneg (|y+g*w|-c*w)
  rw [sub_sq,sq_abs] at k
  linarith only [k]

end PolylogExtractors.Expanded.Experiment

end

/-! ## The ordinary estimate with spare entropy -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem Good.spare (h : q.Good) (e : q.extra = false) (g : ¬ q.p.exactLength) :
    1/q.lam ≤ 3*q.p.eps^2 := by
  have b := h.scale.accuracy
  have a : 2*q.p.b-1 ≤ q.exponent := by
    unfold exactLength at g
    unfold exponent
    have := h.scale.ent.1
    omega
  have k : 3/4 ≤ 1-q.p.δ := by linarith only [h.scale.smaller]
  have r := (mul_le_mul k (pow_le_pow_right₀ (by norm_num) a)
    (show (0:ℝ) ≤ 2^(2*q.p.b-1) by positivity) (by linarith)).trans (h.lam_interval e).1
  have f : q.p.eps^2 * (2:ℝ)^(2*q.p.b-1) = 1/2 := by
    change (1/2^q.p.b)^2 * (2:ℝ)^(2*q.p.b-1) = 1/2
    rw [div_pow,one_pow,← pow_mul,mul_comm q.p.b,← Nat.sub_add_cancel
      (show 1 ≤ 2*q.p.b by omega),pow_succ]
    field_simp
    simp
  apply (div_le_iff₀ q.lam_pos).mpr
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg q.p.eps),f]

theorem Good.ordinary (h : q.Good) (e : q.extra = false) (g : ¬ q.p.exactLength) :
    q.alphabetError + q.missing ≤ 2*q.p.eps := by
  have m : q.missing = 0 := by simp [missing,e,share]
  have k := h.untilted fun s => by simp [bias,τ,g]
  rw [m] at k ⊢
  have b := Avg.mono fun x => q.weighted_square x 0 (2*q.p.eps)
  simp only [Avg.cmul,Avg.add,Avg.div,q.row_weight,mul_one,zero_mul,add_zero] at b k
  have a : 1+4*q.p.δ ≤ 11/10 := by linarith only [h.scale.smaller]
  have l : avg (fun z => q.U z^2) / q.lam ≤ 11/10*(3*q.p.eps^2) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (h.total_second.trans a) (h.spare e g)
      (one_div_nonneg.mpr q.lam_pos.le) (by norm_num)
  have d : q.p.δ ≤ q.p.eps^2/1000 := by
    linarith only [h.scale.roundoff,q.p.precision,
      mul_nonneg q.p.precision.le (Nat.cast_nonneg q.p.t)]
  apply le_of_mul_le_mul_left _ q.p.eps_pos
  linarith only [b,l,d,mul_le_mul_of_nonneg_left k q.p.eps_pos.le,
    mul_le_of_le_one_left q.p.precision.le q.p.eps_le_one,sq_nonneg q.p.eps]

end PolylogExtractors.Expanded.Experiment

end
