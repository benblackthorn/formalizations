module

public import PEExpandedRemainder

public section
noncomputable section

/-! # The weighted second moment on any list of rows and names -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem target_density (q : Experiment) (W : q.Ω → ℝ) :
    avg (fun z : q.Cell => W z.1 * ((Nat.card q.Ω : ℝ) * q.prob z.1.val)) =
      ∑ s, W s * q.prob s.val := by
  have a : 0 < (Fintype.card q.Ω:ℝ) := by positivity
  rw [Avg.product]
  simp only [Avg.const]
  rw [avg,Nat.card_eq_fintype_card,div_eq_iff a.ne',sum_mul]
  exact sum_congr rfl fun s _ => by ring

theorem Good.row_second (h : q.Good) {Q : q.Row → q.Ω → ℝ}
    (b : ∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 1) (r : q.Row) :
    avg (fun z : q.Cell => Q r z.1 * q.U (r,z)^2) ≤
      avg (fun z => q.correction Q (r,z)) +
      (q.tax + avg (fun z : q.Cell => Q r z.1 * ((Nat.card q.Ω : ℝ) * q.prob z.1.val))) +
      ∑ s, q.factor r * (Q r s * q.rest r.2 s r.1) := by
  obtain ⟨y,a⟩ := r
  rw [cell_average,correction_avg,target_density,← mul_sum,mul_add]
  apply add_le_add_left
  obtain ⟨n,m,_⟩ := q.factor_ok (y,a)
  apply (mul_le_mul_of_nonneg_left (aggregate h a y (b (y,a))) n).trans
  rw [mul_add,← mul_assoc (q.factor (y,a)) (q.N _)]
  apply add_le_add le_rfl
  exact mul_le_of_le_one_left (add_nonneg q.tax_nn (sum_nonneg fun s _ =>
    mul_nonneg (b _ _).1 (q.prob_nn _))) m

theorem Good.second (h : q.Good) (Q : q.Row → q.Ω → ℝ)
    (b : ∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 1) :
    avg (fun z : q.Trial => Q z.1 z.2.1 * q.U z^2) ≤
      avg (fun z : q.Trial => Q z.1 z.2.1 * ((Nat.card q.Ω : ℝ)*q.prob z.2.1.val)) +
        4*q.p.δ := by
  rw [Avg.product]
  apply (Avg.mono (h.row_second b)).trans
  rw [Avg.add,Avg.add,Avg.add,Avg.const,← Avg.product (q.correction Q),
    Avg.product (fun z : q.Trial => Q z.1 z.2.1 * ((Nat.card q.Ω : ℝ) * q.prob z.2.1.val))]
  have u := pow_le_of_le_one q.p.precision.le q.p.tiny (by decide : (3:ℕ) ≠ 0)
  linarith only [(abs_le.mp (h.correction_le b)).2,h.tax_bound,
    (abs_le.mp (h.remainder b)).2,u]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Hash balance under the two parsing rules -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

open PolylogExtractors.Experiment (deviation deviation_nn full_deviation)

/-- Mass assigned to a given output by the chosen hash. -/
@[expose] def load (q : Experiment) (p : Word q.p.k → ℝ) (z : q.Cell) :=
  marginalLaw p (q.hash z.1.val ∘ q.X) z.2

/-- Total absolute deviation of one hash from equal output masses. -/
@[expose] def drift (q : Experiment) (p : Word q.p.k → ℝ) (s : q.p.Code) :=
  deviation p (q.hash s ∘ q.X)

/-- Pointwise and total mass conditions for the hashing estimate. -/
@[expose] def ample (q : Experiment) (p : Word q.p.k → ℝ) :=
  (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ (2:ℝ)^(q.p.m-3*q.p.u) ≤ ∑ x, p x

theorem ample.nonneg {p : Word q.p.k → ℝ} (t : q.ample p) : 0 ≤ ∑ x, p x :=
  sum_nonneg fun x _ => (t.1 x).1

theorem load_formula (q : Experiment) (p : Word q.p.k → ℝ) (z : q.Cell) :
    q.load p z = ∑ x, if q.hash z.1.val (q.X x) = z.2 then p x else 0 :=
  by
    apply sum_congr rfl
    intro x _
    split_ifs <;> first | rfl | contradiction

theorem load_nonneg {p : Word q.p.k → ℝ} (b : ∀ x, 0 ≤ p x)
    (z : q.Cell) : 0 ≤ q.load p z := Net.marg_pos b _ _

theorem load_sum (q : Experiment) (p : Word q.p.k → ℝ) (s : q.Ω) :
    (∑ c, q.load p ⟨s,c⟩) = ∑ x, p x := Net.marg_sum p (q.hash s.val ∘ q.X)

theorem drift_eq (q : Experiment) (p : Word q.p.k → ℝ) (s : q.Ω) :
    q.drift p s.val = ∑ c, |q.load p ⟨s,c⟩ - (∑ x, p x)/q.capacity s.val| :=
  rfl

theorem drift_nn (q : Experiment) (p : Word q.p.k → ℝ) (s : q.p.Code) :
    0 ≤ q.drift p s := deviation_nn _ _

theorem both_drift (h : q.Basic) {p : Word q.p.k → ℝ} (b : q.ample p) :
    ∑ s : q.Ω, q.prob s.val*q.drift p s.val ≤ 8*q.p.δ*(∑ x, p x) := by
  let H (s : q.p.Code) := 2*(1/2^(q.p.width s) * q.drift p s)
  trans ∑ s : q.p.Code, H s
  · refine sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (subset_univ _) (fun i _ => ?_) (fun i _ _ => ?_)
    · unfold H
      rw [← mul_assoc,mul_one_div]
      exact mul_le_mul_of_nonneg_right (h.light i) (q.drift_nn _ _)
    have c := q.drift_nn p i
    unfold H
    positivity
  have l : ∑ t : Word q.p.d, 1/2^q.p.d * q.drift p t ≤ 2*q.p.δ*(∑ x, p x) :=
    full_deviation q.X h.injX h.reader b.1 b.2
  unfold H width
  rw [← mul_sum]
  linarith only [l,mul_nonneg q.p.precision.le b.nonneg]

end PolylogExtractors.Expanded.Experiment

end

/-! ## The three first-coordinate distributions used for trimming -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Before testing a label against the second input. -/
@[expose] def original (q : Experiment) (a : q.Label) (x : Word q.p.k) : ℝ :=
  if q.inA a x then 1 else 0

/-- The exact row at one value of the second input. -/
@[expose] def actual (q : Experiment) (r : q.Row) (x : Word q.p.k) : ℝ :=
  if q.label x r.1 = r.2 then 1 else 0

theorem original_sum (q : Experiment) (a : q.Label) :
    ∑ x, q.original a x = q.extent a := by
  simp only [original,extent,sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem actual_sum (q : Experiment) (r : q.Row) :
    ∑ x, q.actual r x = q.N r := (q.counted _ _).symm

theorem legal (q : Experiment) (r : q.Row) (x : Word q.p.k) :
    0 ≤ q.actual r x ∧ q.actual r x ≤ 1 := by rw [actual]; split <;> norm_num

theorem Basic.strength (h : q.Basic) : (2:ℝ)^(q.p.m-3*q.p.u) ≤ q.p.δ*q.base :=
  h.reserve.trans (mul_le_of_le_one_left
    (mul_nonneg (precision _).le q.base_pos.le) (tiny _))

theorem for_weight (h : q.Basic) {a : q.Label} (f : q.funded a) :
    q.ample (q.wt a) := by
  refine ⟨fun x => ⟨q.wt_nn _ _,q.wt_one _ _⟩,?_⟩
  rw [q.bar_sum]
  exact h.strength.trans f

theorem for_row (h : q.Basic) {r : q.Row} (f : q.funded r.2) (k : q.large r) :
    q.ample (q.actual r) := by
  refine ⟨q.legal r,?_⟩
  rw [q.actual_sum]
  exact h.reserve.trans (label_weight f k)

theorem W_sum (q : Experiment) (r : q.Row) (z : q.Cell) :
    q.W (r,z) = ∑ x, if q.hash z.1.val (q.X x) = z.2 ∧ q.trim r.2 z x then
      q.actual r x else 0 := by
  rw [W,Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  rw [actual]
  split_ifs <;> first | rfl | (simp only [eligible,← q.fitted] at *; tauto)

end PolylogExtractors.Expanded.Experiment

end

/-! ## The row law with an independent seed -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

@[expose] def prediction (q : Experiment) (z : q.Trial) :=
  q.prob z.2.1.val * q.W z

@[expose] def adjusted (q : Experiment) (z : q.Trial) :=
  (1 + q.bias z.2.1) * q.mean z.1

theorem adjusted_nonneg (q : Experiment) (z : q.Trial) : 0 ≤ q.adjusted z :=
  mul_nonneg (by linarith only [(abs_le.mp (q.bias_le z.2.1)).1])
    (div_nonneg (q.N_nn _) q.cell_pos.le)

/-- Untrimmed reference counts. -/
@[expose] def refcount (q : Experiment) (z : q.Trial) :=
  q.prob z.2.1.val * q.load (q.actual z.1) z.2

theorem refcount_nn (q : Experiment) (z : q.Trial) : 0 ≤ q.refcount z :=
  mul_nonneg (q.prob_nn _) (load_nonneg (fun x => (q.legal _ x).1) _)

theorem refs (q : Experiment) (r : q.Row) :
    ∑ z, q.refcount (r,z) = q.N r := by
  rw [Fintype.sum_prod_type]
  simp only [refcount,← mul_sum,load_sum,actual_sum,← sum_mul,sum_prob,one_mul]

theorem seed_drift (q : Experiment) (r : q.Row) (s : q.Ω) :
    ∑ c, |q.refcount (r,⟨s,c⟩) - q.adjusted (r,⟨s,c⟩)| ≤
      q.prob s.val*q.drift (q.actual r) s.val +
      |q.prob s.val-(1+q.bias s)*(q.capacity s.val/Nat.card q.Cell)| * q.N r := by
  have cap := q.capacity_pos s.val
  have a := q.N_nn r
  have b := q.prob_nn s.val
  rw [q.drift_eq,q.actual_sum,mul_sum]
  let E := |q.prob s.val-(1+q.bias s)*(q.capacity s.val/Nat.card q.Cell)| * q.N r
  have e : E = ∑ _ : Word (q.l-q.p.width s.val), E/q.capacity s.val := by
    rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real]
    exact (mul_div_cancel₀ E cap.ne').symm
  unfold E at e
  rw [e,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have u : q.refcount (r,⟨s,c⟩)-q.adjusted (r,⟨s,c⟩) =
      q.prob s.val*(q.load (q.actual r) ⟨s,c⟩-q.N r/q.capacity s.val) +
        (q.prob s.val-(1+q.bias s)*(q.capacity s.val/Nat.card q.Cell))*q.N r/q.capacity s.val := by
    rw [refcount,adjusted,mean]
    dsimp only
    have k := q.cell_pos
    field_simp
    ring
  rw [u]
  apply (abs_add_le _ _).trans
  simp only [abs_div,abs_mul,abs_of_nonneg b,abs_of_nonneg a,abs_of_pos cap,le_refl]

theorem Basic.reference (h : q.Basic) {r : q.Row} (f : q.funded r.2) (g : q.large r) :
    ∑ z, |q.refcount (r,z) - q.adjusted (r,z)| ≤ 9*q.p.δ*q.N r := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun s _ => q.seed_drift r s).trans ?_
  rw [sum_add_distrib,← sum_mul]
  have a := both_drift h (for_row h f g)
  rw [q.actual_sum] at a
  linarith only [a,mul_le_mul_of_nonneg_right h.close_all (q.N_nn r)]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Averaging first over translations and then over labels -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem row_identity (q : Experiment) (f : q.Trial → ℝ) :
    avg f / q.lam =
      (∑ a : q.Label, avg fun y => ∑ z, f ((y,a),z)) / 2^q.p.k := by
  rw [Avg.product,Avg.product,Avg.interchange]
  have u (a : q.Label) : avg (fun y => avg (fun z => f ((y,a),z))) =
      (avg (fun y => ∑ z, f ((y,a),z))) / Nat.card q.Cell := by
    rw [← Avg.div]
    exact Avg.cong fun _ => by rw [avg,Nat.card_eq_fintype_card]
  simp only [u]
  rw [avg,← Nat.card_eq_fintype_card,← sum_div,lam,base]
  have p := q.label_pos
  have t := q.cell_pos
  field_simp

theorem row_test (q : Experiment) (f : q.Trial → ℝ) (a b : ℝ)
    (h : ∀ i, avg (fun y => ∑ z, f ((y,i),z)) ≤ a*q.bar i + b*q.base) :
    avg f / q.lam ≤ a+b := by
  rw [row_identity,div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    sum_bar,add_mul,← q.count_rows]
  exact le_of_eq (by ring)

/-- Points lost by deleting an entire row. -/
@[expose] def waste (q : Experiment) (r : q.Row) :=
  if q.funded r.2 ∧ q.large r then (0:ℝ) else q.N r

theorem waste_nn (q : Experiment) (r : q.Row) : 0 ≤ q.waste r := by
  unfold waste
  split
  · exact le_rfl
  exact q.N_nn _

theorem waste_bound (q : Experiment) (a : q.Label) :
    avg (fun y => q.waste (y,a)) ≤ q.p.δ*q.bar a+q.p.δ*q.base := by
  have d := precision q.p
  by_cases g : q.funded a
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg d.le q.base_pos.le))
    apply Avg.le
    intro y
    by_cases b : q.large (y,a)
    · simp only [waste,ite_eq_left (And.intro g b)]
      exact mul_nonneg d.le (q.bar_nn _)
    rw [waste,ite_eq_right (fun u => b u.2)]
    exact le_of_not_ge b
  have e : avg (fun y => q.waste (y,a)) = q.bar a :=
    Avg.cong fun y => by simp [waste,g]
  exact e.le.trans ((le_of_not_ge g).trans (le_add_of_nonneg_left
    (mul_nonneg d.le (q.bar_nn _))))

theorem Basic.whole_ref (h : q.Basic) (r : q.Row) :
    ∑ z, |q.refcount (r,z)-q.adjusted (r,z)| ≤ 9*q.p.δ*q.N r + 3*q.waste r := by
  by_cases w : q.funded r.2 ∧ q.large r
  · exact (h.reference w.1 w.2).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (q.waste_nn _)))
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num)
    (precision _).le) (q.N_nn _)))
  trans ∑ z, (q.refcount (r,z)+2*q.mean r)
  · refine sum_le_sum fun z _ => (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (q.refcount_nn _),abs_of_nonneg (q.adjusted_nonneg _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (q.bias_le z.1)).2] : 1 + q.bias z.1 ≤ 2)
      (div_nonneg (q.N_nn _) q.cell_pos.le))
  rw [waste,ite_eq_right w,sum_add_distrib,refs,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,mean,mul_left_comm _ (2:ℝ),mul_div_cancel₀ _ q.cell_pos.ne']
  exact le_of_eq (by ring)

theorem Basic.reference_error (h : q.Basic) :
    avg (fun z => |q.refcount z - q.adjusted z|) / q.lam ≤ 15*q.p.δ := by
  refine (q.row_test _ (12*q.p.δ) (3*q.p.δ) ?_).trans (le_of_eq (by ring))
  intro i
  refine (Avg.mono fun y => h.whole_ref (y,i)).trans ?_
  rw [Avg.add,Avg.cmul,Avg.cmul]
  unfold bar
  have g := q.waste_bound i
  unfold bar at g
  linarith

end PolylogExtractors.Expanded.Experiment

end
