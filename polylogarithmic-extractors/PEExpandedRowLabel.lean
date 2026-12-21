module

public import PEJointChangesPreferred

public section
noncomputable section

/-! # Uniform upper bounds on seed probabilities -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

namespace Basic

theorem light (h : q.Basic) (s : q.Ω) : q.prob s.val ≤ 2/2^q.p.d := by
  by_cases f : q.extra = false
  · rw [h.base_prob f]
    have e : q.p.τ q.extra * mark s.val ≤ 1 := (abs_le.mp (q.bias_le s)).2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have r : ((2:ℝ)^q.p.d)^2 ≤ 2^q.p.e := by rw [e,pow_add,sq]
  have w := (abs_le.mp (h.close s)).2
  rw [bias_zero _ (Bool.eq_true_of_not_eq_false f),add_zero,one_mul,h.cap_ratio,width] at w
  have t : (2:ℝ)^q.p.d/2 + 1 ≤ q.p.share q.extra * 2^q.p.d := by
    rw [Bool.eq_true_of_not_eq_false f]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.scale.half_keep (by positivity))
    field_simp
    exact le_rfl
  apply le_trans (sub_le_iff_le_add.mp w)
  apply le_trans (add_le_add (one_div_le_one_div_of_le (by positivity) r)
    (one_div_le_one_div_of_le (by positivity) t))
  have l : (1:ℝ) ≤ 2^q.p.d := one_le_pow₀ (by norm_num)
  field_simp
  linarith

theorem close_all (h : q.Basic) :
    ∑ s : q.Ω, |q.prob s.val-(1 + q.bias s)*(q.capacity s.val/Nat.card q.Cell)| ≤ q.p.δ := by
  have a := sum_le_sum (s := univ) fun s _ => h.close s
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    ← div_eq_mul_one_div] at a
  refine a.trans ?_
  have l : (Nat.card q.Ω:ℝ) ≤ 2^q.p.d := by exact_mod_cast q.seeds_le
  rw [δ,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right l (by positivity)).trans
  rw [← pow_add]
  have := h.scale.sizes
  exact pow_le_pow_right₀ (by norm_num) (by unfold e; omega)

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## Formal label counts and the available cells -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem count_rows (q : Experiment) : q.base * Nat.card q.Label = 2^q.p.k :=
  div_mul_cancel₀ _ q.label_pos.ne'

theorem count_cells (q : Experiment) : q.lam * Nat.card q.Cell = q.base :=
  div_mul_cancel₀ _ q.cell_pos.ne'

theorem rate (q : Experiment) :
    q.lam = (2:ℝ)^q.p.k / 2^q.p.obs /
      (((Nat.card q.Cell:ℝ)+1)^q.p.t * Nat.card q.Cell) := by
  rw [lam,base,labels,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,div_mul_eq_div_div,div_mul_eq_div_div]

namespace Basic

/-- The observation consumes exactly its width in the exponent of the mean. -/
theorem effective_rate (h : q.Basic) :
    q.lam = (2:ℝ)^q.p.effective / (((Nat.card q.Cell:ℝ)+1)^q.p.t * Nat.card q.Cell) := by
  rw [q.rate,← h.scale.effective_add_obs,pow_add,mul_div_cancel_right₀ _ (by positivity)]

theorem between (h : q.Basic) :
    q.p.k ≤ q.p.obs + q.p.m*q.p.t + (q.p.m + (2*q.p.b+q.p.t)) := by
  have k := h.scale.effective_add_obs
  have g := h.scale.ent.2
  rw [mul_add,add_mul,one_mul,mul_comm q.p.t,mul_one] at g
  omega

theorem row_sizes (h : q.Basic) :
    (2:ℝ)^(q.p.obs + q.p.m*q.p.t) ≤ Nat.card q.Label ∧
    (Nat.card q.Label:ℝ) ≤ 2^(q.p.obs + (q.p.m+2)*q.p.t) := by
  rw [labels,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    pow_add (2:ℝ) q.p.obs,pow_add (2:ℝ) q.p.obs,pow_mul,pow_mul]
  have z := h.band
  have f : q.l ≤ q.p.m+1 := by unfold l; cases q.extra <;> simp
  have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) f
  have v : 1 ≤ (2:ℝ)^(q.p.m+1) := one_le_pow₀ (by norm_num)
  rw [pow_succ (2:ℝ) (q.p.m+1)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem row_upper (h : q.Basic) : q.base ≤ 2^(q.p.m+(2*q.p.b+q.p.t)) := by
  rw [base,div_le_iff₀ q.label_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.row_sizes.1 (by positivity))
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ (by norm_num) h.between

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## The cost of rounding and the extra cell -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem slots_ratio {M : ℝ} (p : 0 < M) (t : ℕ) :
    1 - t/M ≤ (M/(M+1))^t := by
  have u : 1/(M+1) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < M+1)).mpr (by linarith)
  have v : M/(M+1) = 1 + -(1/(M+1)) := by field_simp; ring
  have k := one_div_le_one_div_of_le p (show M ≤ M+1 by linarith)
  rw [v]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
  rw [div_eq_mul_one_div (t:ℝ)]
  linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) t)]

theorem allowed_rate (h : q.Basic) (v : q.p.second) :
    q.p.eps * (2^q.p.slack * q.p.share true^(q.p.t+1)) ≤ 9/20*q.p.increment := by
  have r : q.p.eps * 2^q.p.slack * q.p.preferred^(q.p.t+1) ≤ 4/9*q.p.increment :=
    (div_le_iff₀ h.scale.increment_pos).mp v.2
  have e := q.p.eps_pos
  have k := mul_le_mul_of_nonneg_left (h.scale.rounded_power v.1)
    (show 0 ≤ q.p.eps * 2^q.p.slack by positivity)
  linarith only [r,k,h.scale.increment_pos]

theorem Basic.extra_capacity (h : q.Basic) (e : q.extra = true) :
    (Nat.card q.Cell:ℝ)^(q.p.t+1) / 2^q.p.effective =
      8*q.p.eps^2*(2^q.p.slack*q.p.share true^(q.p.t+1)) := by
  have a : ((2:ℝ)^(q.p.m+1))^(q.p.t+1)*(2^q.p.b)^2 = 2^q.p.effective*8*2^q.p.slack := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,
      mul_comm (q.p.m+1),mul_comm q.p.b,h.scale.ranges.2.2.2]
  rw [h.alphabet,l,e,show Bool.toNat true = 1 by rfl,mul_pow,show q.p.eps = 1/(2:ℝ)^q.p.b by rfl]
  field_simp
  linear_combination q.p.share true^(q.p.t+1) * a

theorem Basic.inverse_rate (h : q.Basic) (e : q.extra = true) (v : q.p.second) :
    1/q.lam ≤ 37/10*q.p.eps*q.p.increment := by
  let M := (Nat.card q.Cell:ℝ)
  have m : 0 < M := q.cell_pos
  have f : 1-q.p.δ ≤ (M/(M+1))^q.p.t := by
    apply le_trans _ (slots_ratio m q.p.t)
    apply sub_le_sub_left
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      h.band.1).trans h.scale.deep
  have c : 1/q.lam * (M/(M+1))^q.p.t = M^(q.p.t+1)/2^q.p.effective := by
    rw [h.effective_rate]
    change 1/((2:ℝ)^q.p.effective/((M+1)^q.p.t*M)) * _ = _
    rw [div_pow,pow_succ M]
    field_simp
  rw [h.extra_capacity e] at c
  have k : 999/1000 ≤ (M/(M+1))^q.p.t := by linarith only [f,h.scale.smaller]
  have d := mul_le_mul_of_nonneg_left k (one_div_nonneg.mpr q.lam_pos.le)
  rw [c] at d
  have r := mul_le_mul_of_nonneg_left (allowed_rate h v) q.p.eps_pos.le
  linarith only [d,r,mul_pos q.p.eps_pos h.scale.increment_pos]

end PolylogExtractors.Expanded.Experiment

end

/-! ## The occupancy in the ordinary and the tilted cases -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

@[expose] def exponent (q : Experiment) := q.p.effective - (q.p.t+1)*q.p.m

namespace Basic

theorem lam_base (h : q.Basic) (e : q.extra = false) :
    q.lam = ((Nat.card q.Cell:ℝ)/(Nat.card q.Cell+1))^q.p.t * 2^q.exponent := by
  let M := (Nat.card q.Cell:ℝ)
  have g : 0 < M := q.cell_pos
  have u : (q.p.t+1)*q.p.m ≤ q.p.effective := by
    have := h.scale.ent
    have := h.scale.accuracy
    omega
  have a : M^(q.p.t+1)*2^q.exponent = 2^q.p.effective := by
    unfold M
    rw [h.base_alphabet e,← pow_mul,← pow_add,mul_comm q.p.m,exponent,Nat.add_sub_of_le u]
  rw [h.effective_rate,← a]
  change M^(q.p.t+1)*2^q.exponent / ((M+1)^q.p.t*M) = (M/(M+1))^q.p.t * _
  rw [div_pow,pow_succ]
  field_simp

theorem lam_interval (h : q.Basic) (e : q.extra = false) :
    (1-q.p.δ)*2^q.exponent ≤ q.lam ∧ q.lam ≤ 2^q.exponent := by
  have p := q.cell_pos
  have k := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) q.p.t) (by positivity)
    h.band.1).trans h.scale.deep
  rw [h.lam_base e]
  refine ⟨mul_le_mul_of_nonneg_right
    ((sub_le_sub_left k 1).trans (slots_ratio p _)) (by positivity),?_⟩
  apply mul_le_of_le_one_left (by positivity)
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem lam_lower (h : q.Basic) : 1/2 ≤ q.lam := by
  by_cases e : q.extra = false
  · have a : 1/2 ≤ 1-q.p.δ := by linarith only [h.scale.smaller]
    exact a.trans ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))).trans
      (h.lam_interval e).1)
  have g := Bool.eq_true_of_not_eq_false e
  have t := h.more g
  have inc := h.scale.increment_pos
  have a : q.p.eps * q.p.increment ≤ (1/2)*(1/2) :=
    mul_le_mul h.scale.eps_bound (t.1.trans h.scale.eps_bound) inc.le (by norm_num)
  have b : 1/q.lam ≤ 2 := by linarith only [h.inverse_rate g t,a]
  linarith only [(div_le_iff₀ q.lam_pos).mp b]

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## Translate the recorded hashes and recover the unique label -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- The specified seed, viewed in its actual image. -/
@[expose] def seedAt (q : Experiment) (z : Word q.p.n) : q.Ω :=
  q.pull (q.G z)

/-- The i-th argument supplied by the two changes. -/
@[expose] def rival (q : Experiment) (i : Fin q.p.t) (x : Word q.p.k) (y : Word q.ky) :=
  q.f i (q.X x) + q.g i (q.Y y)

/-- The argument whose value is being extracted. -/
@[expose] def main (q : Experiment) (x : Word q.p.k) (y : Word q.ky) := q.X x + q.Y y

/-- The seed and hash placed on a cell by a first coordinate. -/
@[expose] def locate (q : Experiment) (s : q.Ω) (x : Word q.p.n) : q.Cell :=
  ⟨s,q.hash s.val x⟩

/-- Retain the observation and subtract the known hash contributions from the reports. -/
@[expose] def label (q : Experiment) (x : Word q.p.k) (y : Word q.ky) : q.Label :=
  ⟨q.A x y,fun i => if q.rival i x y = q.main x y then none
    else some (q.locate (q.seedAt (q.rival i x y)) (q.f i (q.X x)))⟩

theorem label_fits (q : Experiment) (x : Word q.p.k) (y : Word q.ky) :
    q.inA (q.label x y) x ∧ q.agrees (q.label x y) x y := by
  refine ⟨?_,rfl,?_⟩
  · intro i c h
    dsimp only [label] at h
    split at h
    · contradiction
    cases Option.some.inj h
    rfl
  intro i
  dsimp only [label]
  by_cases e : q.rival i x y = q.main x y
  · rw [ite_eq_left e]
    exact e
  rw [ite_eq_right e]
  exact ⟨e,rfl⟩

theorem fitted (q : Experiment) (x : Word q.p.k) (y : Word q.ky) (a : q.Label) :
    q.inA a x ∧ q.agrees a x y ↔ q.label x y = a := by
  refine ⟨fun ⟨b,c⟩ => ?_,fun h => h ▸ q.label_fits x y⟩
  refine Prod.ext c.1 ?_
  funext i
  have u := c.2 i
  dsimp only [label]
  cases g : a.2 i with
  | none =>
    rw [g] at u
    exact ite_eq_left u
  | some z =>
    rw [g] at u
    have t : q.rival i x y ≠ q.main x y ∧ q.S (q.rival i x y) = z.1.val := u
    rw [ite_eq_right t.1]
    have e : q.seedAt (q.rival i x y) = z.1 := Subtype.ext t.2
    rw [e,locate,b i z g]

theorem counted (q : Experiment) (a : q.Label) (y : Word q.ky) :
    q.N (y,a) = ∑ x, if q.label x y = a then 1 else 0 := by
  rw [N,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [fitted]
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : q.label x y = a <;> simp [e]

theorem sum_N (q : Experiment) (y : Word q.ky) :
    ∑ a, q.N (y,a) = 2^q.p.k := by
  simp only [q.counted]
  rw [sum_comm]
  trans ∑ _ : Word q.p.k, (1:ℝ)
  · refine sum_congr rfl fun x _ => ?_
    refine (sum_eq_single_of_mem (q.label x y) (mem_univ _) ?_).trans ?_
    · intro i _ u
      exact ite_eq_right (Ne.symm u)
    exact ite_eq_left rfl
  simp

theorem N_nn (q : Experiment) (r : q.Row) : 0 ≤ q.N r := Nat.cast_nonneg _

theorem sum_bar (q : Experiment) : ∑ a, q.bar a = 2^q.p.k := by
  unfold bar
  rw [← Avg.sum]
  simp only [sum_N,Avg.const]

theorem bar_nn (q : Experiment) (a : q.Label) : 0 ≤ q.bar a :=
  Avg.nonneg fun y => q.N_nn (y,a)

theorem normalized (q : Experiment) : avg q.v = 1 := by
  rw [Avg.product]
  refine (Avg.cong (g := fun _ => 1) fun y => ?_).trans (Avg.const 1)
  simp only [v,avg,← sum_div,sum_N,← Nat.card_eq_fintype_card]
  rw [div_eq_iff q.label_pos.ne',div_eq_iff q.base_pos.ne',one_mul,mul_comm,q.count_rows]

theorem relation (q : Experiment) (r : q.Row) : q.mean r = q.lam*q.v r := by
  rw [mean,lam,v]
  have b := q.base_pos
  have c := q.cell_pos
  field_simp

end PolylogExtractors.Expanded.Experiment

end
