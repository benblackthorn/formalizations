module

public import PEExpandedAverageRows

public section
noncomputable section

/-! # Lost mass from individual hash cells -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem actual_mean (q : Experiment) (a : q.Label) (x : Word q.p.k) :
    avg (fun y => q.actual (y,a) x) = q.wt a x := by
  simp only [actual,wt,fitted]

theorem average_load (q : Experiment) (a : q.Label) (z : q.Cell) :
    avg (fun y => q.load (q.actual (y,a)) z) = q.load (q.wt a) z := by
  simp only [q.load_formula,Avg.sum]
  apply sum_congr rfl
  intro x _
  by_cases e : q.hash z.1.val (q.X x) = z.2
  · simp only [ite_eq_left e,actual_mean]
  simp only [ite_eq_right e,Avg.czero]

theorem average_W (q : Experiment) (a : q.Label) (z : q.Cell) :
    avg (fun y => q.W ((y,a),z)) =
      ∑ x, if q.hash z.1.val (q.X x) = z.2 ∧ q.trim a z x then q.wt a x else 0 := by
  simp only [q.W_sum,Avg.sum]
  apply sum_congr rfl
  intro x _
  by_cases e : q.hash z.1.val (q.X x) = z.2 ∧ q.trim a z x
  · simp only [ite_eq_left e,actual_mean]
  simp only [ite_eq_right e,Avg.czero]

theorem trim_criterion {a : q.Label} (f : q.funded a) (z : q.Cell) (x : Word q.p.k) :
    q.trim a z x ↔ q.p.δ/q.shapes ≤ q.wt a x ∧
      q.load (q.wt a) z ≤ 2*q.bar a/q.capacity z.1.val := by
  rw [trim,capacity,width,q.load_formula]
  have e : ∀ x, (if q.hash z.1.val (q.X x) = z.2 then q.wt a x/q.bar a else 0) =
      (if q.hash z.1.val (q.X x) = z.2 then q.wt a x else 0)/q.bar a := by
    intro i
    split <;> simp
  simp only [e,← sum_div,div_le_iff₀ f.pos]
  rw [div_mul_eq_mul_div]

theorem low_total {a : q.Label} (z : q.Cell)
    (u : ∀ x, q.p.δ/q.shapes ≤ q.wt a x → q.trim a z x) :
    q.load (q.wt a) z - avg (fun y => q.W ((y,a),z)) ≤
      q.p.δ/q.shapes*q.load (q.original a) z := by
  rw [q.load_formula,q.average_W,q.load_formula,← sum_sub_distrib,mul_sum]
  have d := div_nonneg (precision q.p).le q.shape_pos.le
  refine sum_le_sum fun x _ => ?_
  by_cases b : q.inA a x
  · by_cases t : q.trim a z x
    · simp [original,b,t]
      split <;> simp [d]
    have c := le_of_not_ge (mt (u x) t)
    simp [original,b,t]
    split <;> simp [c]
  simp [original,b,q.wt_zero b]

theorem single_cut {a : q.Label} (f : q.funded a) (z : q.Cell) :
    q.load (q.wt a) z - avg (fun y => q.W ((y,a),z)) ≤
      q.p.δ/q.shapes*q.load (q.original a) z +
      2*|q.load (q.wt a) z - q.bar a/q.capacity z.1.val| := by
  have c : 0 ≤ avg (fun y => q.W ((y,a),z)) := Avg.nonneg fun _ => Nat.cast_nonneg _
  have t := mul_nonneg (div_nonneg (precision q.p).le q.shape_pos.le)
    (show 0 ≤ q.load (q.original a) z from load_nonneg (fun _ => by
      rw [original]; split <;> norm_num) _)
  by_cases k : q.load (q.wt a) z ≤ 2*q.bar a/q.capacity z.1.val
  · refine (low_total z ?_).trans (le_add_of_nonneg_right (by positivity))
    intro x m
    exact (trim_criterion f z x).mpr ⟨m,k⟩
  rw [mul_div_assoc] at k
  linarith only [t,c,k,le_abs_self (q.load (q.wt a) z - q.bar a/q.capacity z.1.val)]

end PolylogExtractors.Expanded.Experiment

end

/-! ## The trimming loss summed over all names -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem cost_at_seed {a : q.Label} (f : q.funded a) (s : q.Ω) :
    avg (fun y => ∑ c, (q.refcount ((y,a),⟨s,c⟩) - q.prediction ((y,a),⟨s,c⟩))) ≤
      q.prob s.val * (q.p.δ/q.shapes*q.extent a + 2*q.drift (q.wt a) s.val) := by
  simp only [refcount,prediction,Avg.sum,Avg.sub,Avg.cmul,average_load,← mul_sub,← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun _ _ => single_cut f _) ?_)
    (q.prob_nn _)
  rw [sum_add_distrib,← mul_sum,load_sum,original_sum,← mul_sum,drift_eq _ _ s,bar_sum]

theorem Basic.trim_loss (h : q.Basic) {a : q.Label} (f : q.funded a) :
    avg (fun y => ∑ z, (q.refcount ((y,a),z) - q.prediction ((y,a),z))) ≤
      q.p.δ/q.shapes*q.extent a + 16*q.p.δ*q.bar a + 2*q.p.δ*q.base := by
  simp only [Fintype.sum_prod_type]
  rw [Avg.sum]
  apply le_trans (sum_le_sum fun s _ => cost_at_seed f s)
  simp only [mul_add,sum_add_distrib,mul_left_comm (q.prob _) (2:ℝ)]
  rw [← sum_mul,q.sum_prob,one_mul,← mul_sum]
  have e := both_drift h (for_weight h f)
  rw [q.bar_sum] at e
  linarith only [e,mul_nonneg q.p.precision.le q.base_pos.le]

end PolylogExtractors.Expanded.Experiment

end

/-! ## The cost of hitting a seed already reported -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Those two cuts that the observer can make before looking at the row size. -/
@[expose] def admitted (q : Experiment) (a : q.Label) (s : q.Ω) :=
  q.funded a ∧ q.fresh a s

/-- Reference counts before deleting small rows. -/
@[expose] def forecast (q : Experiment) (z : q.Trial) :=
  if q.admitted z.1.2 z.2.1 then q.prediction z else 0

theorem prediction_le (q : Experiment) (z : q.Trial) : q.prediction z ≤ q.refcount z := by
  apply mul_le_mul_of_nonneg_left _ (q.prob_nn _)
  rw [← Prod.mk.eta (p := z),W_sum,load_formula]
  apply sum_le_sum
  intro x _
  have k := (q.legal z.1 x).1
  dsimp only
  split_ifs <;> first | exact le_rfl | exact k | tauto

theorem forecast_le (q : Experiment) (z : q.Trial) : q.forecast z ≤ q.refcount z := by
  rw [forecast]
  split
  · exact q.prediction_le _
  exact q.refcount_nn _

theorem Good.used_mass (h : q.Good) (a : q.Label) :
    (∑ s : q.Ω, if q.fresh a s then (0:ℝ) else q.prob s.val) ≤ 2*q.p.δ := by
  let V := univ.image (q.target a)
  have e {s : q.Ω} (m : ¬q.fresh a s) : s ∈ V := by
    unfold fresh at m
    push Not at m
    obtain ⟨i,w,g,rfl⟩ := m
    let j : q.Active a := ⟨i,by simp [g]⟩
    have r : (a.2 j.val).get j.property = w :=
      Option.some.inj ((q.entry a j).symm.trans g)
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Prod.fst r⟩
  trans ∑ s : q.Ω, if s ∈ V then (2:ℝ)/2^q.p.d else 0
  · apply sum_le_sum
    intro s _
    split
    · split <;> positivity
    next k => rw [ite_eq_left (e k)]; exact h.light s
  have c : V.card ≤ q.p.t := card_image_le.trans (by rw [card_univ]; exact q.participation a)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have j : (V.card:ℝ) ≤ q.p.t := by exact_mod_cast c
  refine (mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ (2:ℝ)/2^q.p.d)).trans ?_
  have z := h.tax_bound
  rw [tax,div_eq_mul_one_div] at z
  rw [div_eq_mul_one_div]
  linarith only [z,q.p.precision]

theorem Good.used_loss (h : q.Good) {a : q.Label} (f : q.funded a)
    (y : Word q.ky) :
    ∑ z, (q.prediction ((y,a),z)-q.forecast ((y,a),z)) ≤ 2*q.p.δ*q.N (y,a) := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.used_mass a) (q.N_nn _))
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  by_cases b : q.fresh a s
  · simp [forecast,admitted,f,b]
  simp only [forecast,admitted,b,and_false,ite_false,sub_zero]
  trans ∑ c, q.refcount ((y,a),⟨s,c⟩)
  · exact sum_le_sum fun _ _ => q.prediction_le _
  simp only [refcount,← mul_sum,load_sum,actual_sum,le_refl]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Total mass retained by the reference experiment -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem Good.cost_of_label (h : q.Good) (a : q.Label) :
    avg (fun y => ∑ z, (q.refcount ((y,a),z) - q.forecast ((y,a),z))) ≤
      q.p.δ/q.shapes*q.extent a + 18*q.p.δ*q.bar a + 2*q.p.δ*q.base := by
  by_cases f : q.funded a
  · have m := Avg.mono (h.used_loss f)
    have k := h.trim_loss f
    simp only [sum_sub_distrib,Avg.sub,Avg.cmul] at k m ⊢
    change _ ≤ 2*q.p.δ*q.bar a at m
    linarith only [k,m]
  simp only [forecast,admitted,f,false_and,ite_false,sub_zero,refs]
  have d := precision q.p
  have r := q.shape_pos
  have k : 0 ≤ q.extent a := Nat.cast_nonneg _
  have u := q.bar_nn a
  change q.bar a ≤ _
  exact (show q.bar a ≤ q.p.δ*q.base from le_of_not_ge f).trans
    ((by linarith [mul_pos d q.base_pos] : q.p.δ*q.base ≤ 2*q.p.δ*q.base).trans
      (le_add_of_nonneg_left (by positivity)))

theorem ref_mean (q : Experiment) : avg q.refcount / q.lam = 1 := by
  rw [row_identity]
  simp only [refs]
  change (∑ a, q.bar a) / 2^q.p.k = 1
  rw [q.sum_bar,div_self (by positivity)]

theorem Good.forecast_mass (h : q.Good) :
    1-21*q.p.δ ≤ avg q.forecast / q.lam := by
  have u : avg (fun z => q.refcount z-q.forecast z) / q.lam ≤ 21*q.p.δ := by
    rw [row_identity,div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun a _ => h.cost_of_label a).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_bar,sum_const,card_univ,
      nsmul_eq_mul,← Nat.card_eq_fintype_card]
    have d := precision q.p
    have r := q.shape_pos
    have p := mul_le_mul_of_nonneg_left q.appearances (div_nonneg d.le r.le)
    rw [mul_left_comm _ ((2:ℝ)^q.p.k) _,div_mul_cancel₀ _ r.ne'] at p
    linarith only [p,congrArg (fun x => q.p.δ*x) q.count_rows]
  rw [Avg.sub,sub_div,q.ref_mean] at u
  linarith

theorem size_loss {f : q.Trial → ℝ} (g : ∀ r, ∑ z, f (r,z) ≤ q.N r) :
    avg (fun z => f z - if q.large z.1 then f z else 0) / q.lam ≤ q.p.δ := by
  apply (q.row_test _ q.p.δ 0 ?_).trans_eq (add_zero _)
  intro i
  rw [zero_mul,add_zero]
  apply Avg.le
  intro y
  by_cases k : q.large (y,i)
  · simp only [k,ite_true,sub_self,sum_const_zero]
    exact mul_nonneg (precision _).le (q.bar_nn i)
  simp only [k,ite_false,sub_zero]
  exact (g (y,i)).trans (le_of_not_ge k)

theorem Good.retained (h : q.Good) :
    1-22*q.p.δ ≤ avg (fun z => if q.large z.1 then q.forecast z else 0) / q.lam := by
  have k := size_loss (q := q) (f := q.forecast)
    (fun r => (sum_le_sum fun z _ => q.forecast_le (r,z)).trans_eq (q.refs r))
  rw [Avg.sub,sub_div] at k
  linarith only [h.forecast_mass,k]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Replacing just the main seed in a test of the complete label -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

open Ordered Compression

theorem Good.resample (h : q.Good) (T : Word q.p.k → q.Label → q.Ω → ℝ)
    (b : ∀ x a, Weight (T x a)) :
    |avg (fun y => avg fun x => q.contrast T x y)| ≤ q.p.δ := by
  have e : avg (fun y => avg fun x => q.contrast T x y) =
      ∑ z : q.Mask × Word q.p.obs, avg (fun y => avg fun x =>
        if q.A x y = z.2 then
          if q.changedAt x y = z.1 then q.contrast T x y else 0 else 0) := by
    simp only [Fintype.sum_prod_type,← Avg.sum]
    simp
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun z _ => h.test_mask z.1 z.2 T b).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,TV.card,← pow_add,Nat.cast_pow,Nat.cast_ofNat,δ]
  field_simp
  rw [← pow_succ,← pow_add]
  have a := q.p.basic
  have n := h.scale.width
  have g := h.scale.sizes
  have t : q.p.t ≤ q.p.t*q.p.e := Nat.le_mul_of_pos_right _ (by omega)
  unfold JointChanges.Plan.a₀
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  unfold JointChanges.Plan.u at *
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end PolylogExtractors.Expanded.Experiment

end

/-! ## A common counting convention for the two experiments -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Real weight depending on the two source indices and a seed. -/
abbrev Ticket (q : Experiment) := Word q.p.k → Word q.ky → q.Ω → ℝ
/-- Real weight depending on the first support index, a label and a seed. -/
abbrev Screen (q : Experiment) := Word q.p.k → q.Label → q.Ω → ℝ

/-- One atom for the actual seed. -/
@[expose] def atom (q : Experiment) (x : Word q.p.k) (y : Word q.ky) (s : q.Ω) : ℝ :=
  if q.seedAt (q.main x y) = s then 1 else 0

/-- The same seed probabilities at every point. -/
@[expose] def free (q : Experiment) : q.Ticket := fun _ _ s => q.prob s.val

/-- Sum the surviving tickets for the label and output of a trial. -/
@[expose] def tally (q : Experiment) (A : q.Ticket) (T : q.Screen) (z : q.Trial) :=
  ∑ x, if q.label x z.1.1 = z.1.2 ∧ q.hash z.2.1.val (q.X x) = z.2.2 then
    A x z.1.1 z.2.1 * T x z.1.2 z.2.1 else 0

theorem tally_sum (q : Experiment) (A : q.Ticket) (T : q.Screen) (y : Word q.ky)
    (f : q.Label → q.Cell → ℝ) :
    ∑ a, ∑ z, q.tally A T ((y,a),z)*f a z =
      ∑ x, ∑ s, A x y s*T x (q.label x y) s*f (q.label x y) (q.locate s (q.X x)) := by
  simp only [tally,sum_mul,ite_mul,zero_mul]
  simp_rw [sum_comm (s := univ) (t := (univ : Finset (Word q.p.k)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (q.label x y) (mem_univ _)]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single_of_mem (show Word (q.l-q.p.d) from q.hash s.val (q.X x)) (mem_univ _)]
    · exact ite_eq_left ⟨rfl,rfl⟩
    intro c _ k
    exact ite_eq_right fun t => k t.2.symm
  intro b _ h
  exact sum_eq_zero fun _ _ => ite_eq_right fun t => h t.1.symm

theorem tally_average (q : Experiment) (A : q.Ticket) (T : q.Screen) :
    avg (q.tally A T) / q.lam =
      avg (fun y => avg fun x => ∑ s, A x y s*T x (q.label x y) s) := by
  rw [q.row_identity,← Avg.sum,← Avg.div]
  refine Avg.cong fun y => ?_
  have k := q.tally_sum A T y (fun _ _ => 1)
  simp only [mul_one] at k
  rw [k,avg,TV.card_real]

theorem tally_atom (q : Experiment) (T : q.Screen) :
    avg (q.tally q.atom T) / q.lam =
      avg (fun y => avg fun x => T x (q.label x y) (q.seedAt (q.main x y))) := by
  rw [q.tally_average]
  simp [atom,ite_mul]

theorem tally_free (q : Experiment) (T : q.Screen) :
    avg (q.tally q.free T) / q.lam =
      avg (fun y => avg fun x => avg (fun w => T x (q.label x y) (q.pull w))) := by
  rw [q.tally_average]
  exact Avg.cong fun y => Avg.cong fun x => (q.by_seed (T x (q.label x y))).symm

theorem Good.replaced (h : q.Good) (T : q.Screen) (b : ∀ x a, Weight (T x a)) :
    |avg (q.tally q.atom T) / q.lam - avg (q.tally q.free T) / q.lam| ≤ q.p.δ := by
  have u := h.resample T b
  simp only [contrast,Avg.sub] at u
  rw [q.tally_atom,q.tally_free]
  exact u

end PolylogExtractors.Expanded.Experiment

end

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

/-- At the exact length, identify the seed tilt, bound the intensity and two moments,
and control the mean error of the tilted model for the retained counts. -/
theorem Good.last_inputs (h : q.Good) (e : q.extra = false) (x : q.p.exactLength)
    (Z : q.Trial → ℤ) (hz : ∀ z, (Z z : ℝ) = q.observed z) :
    let τ : ℝ := 1/2^(10*q.p.B)
    q.p.τ q.extra = τ ∧
    ((1-q.p.δ)*2^(2*q.p.b-2) ≤ q.lam ∧ q.lam ≤ 2^(2*q.p.b-2)) ∧
    (∀ Q : q.Row → q.Ω → ℝ, (∀ r s, |Q r s| ≤ 1) →
      |avg (fun z : q.Trial => Q z.1 z.2.1 * Real.sqrt (q.lam*q.v z.1) * q.U z)| ≤ q.p.δ) ∧
    (∀ Q : q.Row → q.Ω → ℝ, (∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 1) →
      avg (fun z : q.Trial => Q z.1 z.2.1 * q.U z^2) ≤
      avg (fun z : q.Trial => Q z.1 z.2.1 * (1 + τ * mark z.2.1.val)) + 100*q.p.δ) ∧
    avg (fun z : q.Trial => |(Z z : ℝ) - ((1 + τ * mark z.2.1.val) * (q.lam*q.v z.1) +
        Real.sqrt (q.lam*q.v z.1)*q.U z)|) ≤ 100*q.lam*q.p.δ := by
  have a : q.exponent = 2*q.p.b-2 := by
    unfold exactLength at x
    unfold exponent
    omega
  have t : q.p.τ q.extra = 1/2^(10*q.p.B) := ite_eq_left ⟨e,x⟩
  have w := h.lam_interval e
  rw [a] at w
  refine ⟨t,w,?_,?_,?_⟩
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
/-- Apply the last-bit estimate to the retained integer counts.
The bound keeps the slack needed for the final total variation estimate. -/
theorem Good.last_bound (h : q.Good) (bit : JointChanges.LastBit) (e : q.extra = false)
    (x : q.p.exactLength) (Z : q.Trial → ℤ) (hz : ∀ z, (Z z : ℝ) = q.observed z) :
    avg (fun z : q.Trial => |Real.sqrt (q.lam*q.v z.1)*q.U z/q.lam +
      q.bias z.2.1 * q.v z.1|) + 200*q.p.δ ≤ 2*q.p.eps := by
  obtain ⟨t,w,f,s,u⟩ := h.last_inputs e x Z hz
  simp only [bias,t]
  exact bit (Y := q.Row) (S := q.Ω) (C := Word (q.l-q.p.d))
    q.p.B q.p.b h.scale.accuracy (by have := q.p.basic; omega)
    q.lam q.v (fun s => mark s.val) q.U Z w.1 w.2 q.v_nn q.normalized
    (fun s => mark_unit s.val) (h.balanced e) f s u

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

/-! # Absorbing the omitted output share by the second moment -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem Good.second_budget (h : q.Good) (e : q.extra = true) (v : q.p.second) :
    avg (fun z => q.U z^2) / q.lam ≤ 38/10*q.p.eps*q.p.increment := by
  have b : 1 + 4*q.p.δ ≤ 1001/1000 := by linarith only [h.scale.smaller]
  rw [div_eq_mul_one_div]
  exact (mul_le_mul (h.total_second.trans b) (h.inverse_rate e v)
    (one_div_nonneg.mpr q.lam_pos.le) (by norm_num)).trans (by
      linarith only [mul_pos q.p.eps_pos h.scale.increment_pos])

theorem Good.rounding_cost (h : q.Good) :
    q.p.δ * q.p.eps ≤ (1/10000)*q.p.eps*q.p.increment := by
  have a := h.scale.roundoff
  have p : 0 < (q.p.t:ℝ) := by exact_mod_cast h.scale.changes
  have r : q.p.eps^2 ≤ 1 := pow_le_one₀ q.p.eps_pos.le q.p.eps_le_one
  have g := precision q.p
  have f : q.p.δ ≤ 1/10000*q.p.increment := by
    apply (mul_le_mul_iff_left₀ p).mp
    rw [mul_assoc,h.scale.increment_mul]
    linarith only [a,r,g,h.scale.eps_bound]
  linarith only [mul_le_mul_of_nonneg_right f q.p.eps_pos.le]

theorem Good.extra_error (h : q.Good) (e : q.extra = true) (v : q.p.second) :
    q.alphabetError + q.missing ≤ 2*q.p.eps := by
  have r := h.scale.preferred_bounds v.1
  have m : 0 ≤ q.missing := by
    exact sub_nonneg.mpr (h.scale.share_bounds _).2
  have d : q.missing + q.p.increment ≤ q.p.eps := by
    rw [missing,e]
    unfold preferred ListCase.preferred at r
    linarith only [r.1]
  let c := 2*q.p.eps-q.missing
  have p : 0 < c := by unfold c; linarith [h.scale.increment_pos]
  have b := Avg.mono fun x => q.weighted_square x q.missing c
  simp only [Avg.cmul,Avg.add,Avg.div,q.row_weight,mul_one] at b
  have u := mul_le_mul_of_nonneg_left h.residual_mean
    (show 0 ≤ 2*q.missing by positivity)
  have k := mul_le_mul_of_nonneg_left (h.untilted (q.bias_zero e))
    (show 0 ≤ 2*c by positivity)
  apply le_of_mul_le_mul_left _ p
  have s := mul_le_mul_of_nonneg_left d q.p.eps_pos.le
  have f := mul_nonneg m (precision q.p).le
  unfold c at b k ⊢
  linarith only [b,k,u,s,f,h.rounding_cost,h.second_budget e v,
    mul_pos q.p.eps_pos h.scale.increment_pos]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Reading both kinds of reported output from translated cells -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem Good.rounded_error (h : q.Good) (bit : JointChanges.LastBit) :
    q.alphabetError + q.missing ≤ 2*q.p.eps := by
  by_cases g : q.extra = true
  · exact h.extra_error g (h.more g)
  have e := Bool.eq_false_iff.mpr g
  by_cases x : q.p.exactLength
  · exact h.base_exact bit e x
  exact h.ordinary e x

/-- Output before disclosing a summand. -/
@[expose] def result (q : Experiment) (z : Word q.p.n) : Word q.l :=
  q.write (q.locate (q.seedAt z) z)

/-- Restore the known contribution to a hash. -/
@[expose] def translated (q : Experiment) (y : Word q.p.n) (z : q.Cell) :=
  q.write ⟨z.1,z.2+(show Word (q.l-q.p.d) from q.hash z.1.val y)⟩

theorem Good.hash_add (h : q.Good) (s : q.p.Code) (x y : Word q.p.n) :
    q.hash s (x+y) = q.hash s x + q.hash s y := by
  exact h.reader.1 s x y

theorem Good.translate (h : q.Good) (s : q.Ω) (x y : Word q.p.n) :
    q.translated y (q.locate s x) = q.write (q.locate s (x+y)) := by
  simp only [translated,locate,h.hash_add]
  rfl

theorem Good.encode (h : q.Good) (y : Word q.p.n) :
    Function.Injective (q.translated y) := by
  rintro ⟨s,c⟩ ⟨t,b⟩ g
  obtain ⟨r,d⟩ := Prod.mk.inj (h.injective g)
  change s = t at r
  subst t
  exact congrArg (Prod.mk s) (add_right_cancel d)

theorem Good.allowed (h : q.Good) (y : Word q.p.n) (T : Word q.l → ℝ) (b : ∀ z, 0 ≤ T z) :
    ∑ z, T (q.translated y z) ≤ avg T * 2^q.l := by
  rw [avg,TV.card_real,div_mul_cancel₀ _ (by positivity),← sum_image (h.encode y).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => b i

/-- Answers at translated changed positions, keeping the marker. -/
@[expose] def disclosed (q : Experiment) (y : Word q.ky) (a : q.Label) :=
  fun i => (a.2 i).map (q.translated (q.g i (q.Y y)))

theorem Good.answers (h : q.Good) (x : Word q.p.k) (y : Word q.ky) (i : Fin q.p.t) :
    q.disclosed y (q.label x y) i =
    if q.rival i x y = q.main x y then none else some (q.result (q.rival i x y)) := by
  simp only [disclosed,label]
  split
  · rfl
  rw [Option.map_some,h.translate]
  rfl

/-- Histogram identity with a test that can see the whole row. -/
theorem Good.evaluate (h : q.Good) (y : Word q.ky)
    (T : q.Label → Word q.l → ℝ) :
    ∑ a, ∑ z, q.histogram ((y,a),z)*T a (q.translated (q.Y y) z) =
      ∑ x, T (q.label x y) (q.result (q.main x y)) := by
  rw [histogram,q.tally_sum q.atom _ y (fun a z => T a (q.translated (q.Y y) z))]
  simp only [mul_one,atom]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (q.seedAt (q.main x y))]
  · rw [ite_eq_left rfl,one_mul,h.translate]
    rfl
  · intro t _ n
    rw [ite_eq_right (Ne.symm n),zero_mul]
  simp

end PolylogExtractors.Expanded.Experiment

end

/-! ## Testing the actual output word, including the omitted letters -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Count predicted by distributing the row mass equally among the output words. -/
@[expose] def due (q : Experiment) (r : q.Row) : ℝ := q.N r / 2^q.l

/-- Absolute error of one entry of the output histogram. -/
@[expose] def deviation (q : Experiment) (z : q.Trial) : ℝ :=
  |q.histogram z - q.due z.1|

theorem Good.reference_per_word (h : q.Good) (r : q.Row) :
    q.due r = q.lam*(q.p.share q.extra*q.v r) := by
  rw [due,mul_left_comm,← relation,mean,h.alphabet]
  have p : 0 < q.p.share q.extra := by linarith [(h.scale.share_bounds q.extra).1]
  field_simp

theorem Good.deviation_all (h : q.Good) : avg q.deviation / q.lam = q.alphabetError := by
  rw [← Avg.div]
  refine Avg.cong fun z => ?_
  unfold deviation
  rw [h.reference_per_word,← abs_of_pos q.lam_pos,← abs_div,abs_of_pos q.lam_pos,sub_div,
    mul_div_cancel_left₀ _ q.lam_pos.ne']

theorem doubled {a b t : ℝ} (u : 0 ≤ t ∧ t ≤ 1) :
    2*(a*t) ≤ |a-b| + (a-b) + 2*(b*t) := by
  rcases le_total a b with k | k
  · rw [abs_of_nonpos (sub_nonpos.mpr k)]
    linarith only [mul_le_mul_of_nonneg_right k u.1]
  rw [abs_of_nonneg (sub_nonneg.mpr k)]
  linarith only [mul_le_mul_of_nonneg_left u.2 (sub_nonneg.mpr k)]

theorem Good.test_row (h : q.Good) (r : q.Row) (T : Word q.l → ℝ)
    (u : ∀ w, 0 ≤ T w ∧ T w ≤ 1) :
    2*(∑ z, q.histogram (r,z)*(T (q.translated (q.Y r.1) z)-avg T)) ≤
      (∑ z, q.deviation (r,z))+q.missing*q.N r := by
  let t := fun z => T (q.translated (q.Y r.1) z)
  have a := sum_le_sum (s := (univ : Finset q.Cell)) fun z _ =>
    doubled (a := q.histogram (r,z)) (b := q.due r)
      (u (q.translated (q.Y r.1) z))
  have b := mul_le_mul_of_nonneg_left (h.allowed (q.Y r.1) T fun z => (u z).1)
    (show 0 ≤ q.due r from div_nonneg (q.N_nn r) (by positivity))
  have c : q.due r * (avg T * 2^q.l) = q.N r * avg T := by
    rw [due]
    field_simp
  rw [c] at b
  have d : (Nat.card q.Cell:ℝ)*q.due r = q.p.share q.extra*q.N r := by
    rw [h.alphabet,due]
    field_simp
  change q.due r * ∑ z, t z ≤ _ at b
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,histogram_row,
    sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,d] at a
  change 2*(∑ z, q.histogram (r,z)*(t z-avg T)) ≤ _
  simp only [deviation,missing,mul_sub,sum_sub_distrib,← sum_mul,histogram_row]
  unfold t at b ⊢
  linarith only [a,b]

theorem Good.test_sum (h : q.Good) (y : Word q.ky) (T : q.Label → Word q.l → ℝ)
    (u : ∀ a w, 0 ≤ T a w ∧ T a w ≤ 1) :
    2 * ∑ x, (T (q.label x y) (q.result (q.main x y))-avg (T (q.label x y))) ≤
      (∑ a, ∑ z, q.deviation ((y,a),z)) + q.missing*2^q.p.k := by
  have e := h.evaluate y (fun a w => T a w - avg (T a))
  rw [← e,mul_sum,← q.sum_N y,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun a _ => h.test_row (y,a) _ (u a)

theorem Good.test_law (h : q.Good) (bit : JointChanges.LastBit)
    (T : q.Row → Word q.l → ℝ) (u : ∀ r w, 0 ≤ T r w ∧ T r w ≤ 1) :
    avg (fun x => avg fun y =>
      (T (y,q.label x y) (q.result (q.main x y))-avg (T (y,q.label x y)))) ≤ q.p.eps := by
  have k := Avg.mono fun y => h.test_sum y (fun i => T (y,i)) (fun i => u (y,i))
  rw [Avg.cmul,Avg.add,Avg.const] at k
  have s := h.rounded_error bit
  rw [← h.deviation_all,row_identity] at s
  have b := (div_le_iff₀ (by positivity : (0:ℝ) < 2^q.p.k)).mp
    (le_sub_iff_add_le.mpr s)
  rw [← Avg.sum] at b
  rw [Avg.interchange]
  let F := fun x y => T (y,q.label x y) (q.result (q.main x y))-avg (T (y,q.label x y))
  have d (y) : avg (fun x => F x y) = (∑ x, F x y) / 2^q.p.k := by
    rw [avg,TV.card_real]
  change avg (fun y => avg fun x => F x y) ≤ _
  simp_rw [d,Avg.div]
  rw [div_le_iff₀ (by positivity)]
  unfold F
  linarith only [k,b]

end PolylogExtractors.Expanded.Experiment

end

/-! ## At most two tests of the observation in one comparison -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan JointChanges.Compare

variable {q : Experiment} {n d m j k s : ℕ}

theorem Full.level_bound (h : q.Full) :
    q.p.obs+4 ≤ PolylogExtractors.scale q.p.need.n + q.p.need.a + q.p.need.d := by
  change q.p.obs+4 ≤ PolylogExtractors.scale q.p.n + q.p.a₀ + q.p.e
  have u := h.scale.width
  have a := q.p.basic
  unfold JointChanges.Plan.u at u
  unfold JointChanges.Plan.e
  omega

theorem Full.gate (h : q.Full) {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ 2)
    (i : Word q.p.obs) (X : ι → Word q.p.n → Word q.p.k)
    (Y : Word q.p.n → Word q.ky) :
    JointChanges.Compare.Gate q.p.need (fun x y => ∀ j, q.A (X j x) (Y y) = i) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,?_,fun j x y => q.A (X (e j) x) (Y y) = i,?_,?_⟩
  · change _ ≤ 2*q.p.t+1+1
    omega
  · intro j
    exact ⟨q.p.obs+4,by omega,h.level_bound,
      JointCells.pull_level (h.observation i) (X (e j)) Y⟩
  exact fun _ _ => e.surjective.forall

theorem Full.flip (h : q.Full) (i : Word q.p.obs) :
    JointChanges.Compare.Gate q.p.need
      (fun y x => q.A (Function.invFun q.X x) (Function.invFun q.Y y) = i) :=
  JointChanges.Compare.single _ _ (by exact Nat.le_add_left _ _) h.level_bound
    (JointCells.pull_level (h.observation i).flip _ _)

end PolylogExtractors.Expanded.Experiment

end

/-! ## Passing from joint pseudorandomness to the two required comparisons -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset JointChanges.Plan

variable {q : Experiment} {ι A : Type} [Fintype ι] [Nonempty A]

open Ordered Compression

theorem Full.graph (h : q.Full) (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
    (u : ι) (z : ∀ v, P u v) (l : Fintype.card ι ≤ 2)
    (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))
    (S : Finset A) (x : A → ι → Word q.p.k) (ix : ∀ t ∈ S, Function.Injective (x t))
    {B : ℝ} (b0 : 0 ≤ B)
    (b : ∀ r, ((S.filter (fun t => q.X (x t u) = r)).card:ℝ) ≤ B) :
    |∑ t ∈ S, avg (q.tap a s P u F (x t))| ≤ 2^(q.p.m/4)*B + S.card*q.fee := by
  have t := JointChanges.Compare.graph q.p.need h.generator q.Y h.injY h.enough S
    (fun t => q.X (x t u))
    b0 b (q.raw_size a u l) (fun i t => q.recordL a u (x t) i)
    (fun i y => q.recordR a u y i) (fun t => q.markL a (x t)) (q.markR a)
    (q.guards a P) (fun j t => q.guardL a (x t) j) (fun j y => q.guardR a y j)
    (q.testAnswer a s u F) (q.answer_le a s u F v)
    (fun t y => ∀ j, q.A (x t j) y = a.1)
    (fun σ Z => h.gate l a.1 (fun j r => x (σ r) j) Z)
    (fun t => q.tap a s P u F (x t))
    (fun _ _ => q.tap_le _ _ _ _ _ v _) (fun t e y => by
      refine (transfer h.toBasic a s P u z F _ (ix t e) y).trans ?_
      split_ifs <;> first | rfl | contradiction)
  apply t.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (q.guard_size a P l)) (by positivity)) (by positivity))

theorem Full.mask (h : q.Full) (D : q.Mask) (i₀ : Word q.p.obs)
    (T : Word q.p.k → q.Label → q.Ω → ℝ)
    (b : ∀ x a, Weight (T x a)) :
    |avg (fun y => avg fun x => if q.A x y = i₀ then
      if q.changedAt x y = D then q.contrast T x y else 0 else 0)| ≤
      2*(1/2^(q.p.a₀)) := by
  have c : q.p.need.k ≤ q.p.k := by
    change q.p.m/4 ≤ _
    have e := h.scale.valid_m
    omega
  have j : Fintype.card (↥D) ≤ q.p.need.R := by
    change _ ≤ 2*q.p.t+1
    have u := Fintype.card_subtype_le (fun i => i ∈ D)
    rw [Fintype.card_fin] at u
    exact u.trans (by omega)
  let B := fun y x => q.A (Function.invFun q.X x) (Function.invFun q.Y y) = i₀
  have e := JointChanges.Compare.test q.p.need h.generator (image_source q.Y h.injY h.enough)
    (image_source q.X h.injX c) j (fun i => q.g i.val) (fun i => q.f i.val)
    (T := q.maskTest D i₀ T) (fun _ _ _ => b _ _ _) B (h.flip i₀)
  have a := (e.eq (q.leftMark D) (q.rightMark D)).plain
  let r := fun y x => if B y x then
    if q.leftMark D y = q.rightMark D x then q.view D i₀ T y x else 0 else 0
  apply le_trans _ a
  apply le_of_eq
  congr 1
  trans avg (fun y => avg fun x => r (q.Y y) (q.X x))
  · refine Avg.cong fun y => Avg.cong fun x => ?_
    simp only [r,B,Function.leftInverse_invFun h.injX x,Function.leftInverse_invFun h.injY y]
    split
    · next hx => exact (projected_view h.toBasic D i₀ T x y hx).symm
    rfl
  rw [← pull2]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [r,mul_ite,mul_zero]
  split_ifs <;> rfl

theorem Full.good (h : q.Full) : q.Good :=
  ⟨h.toBasic,h.mask,fun a s P u z l F v S x ix => h.graph a s P u z l F v S x ix⟩

end PolylogExtractors.Expanded.Experiment

end

/-! ## Using the two comparisons for a complete numerical experiment -/

section

namespace PolylogExtractors.Expanded
open Classical Finset
open JointChanges (Scheme Plan LastBit)

variable {v : Plan} {a : Bool} {l : ℕ}

/-- A scheme evaluated on support indices of two independent sizes. -/
@[expose] def trial (r : Scheme v a) (X : Word v.k → Word v.n) (Y : Word l → Word v.n)
    (A : Word v.k → Word l → Word v.obs) (f g : Changes v.n v.t) : Experiment :=
  ⟨v,a,X,l,Y,A,f,g,r.G,r.H⟩

theorem flat {r : Scheme v a} (bit : LastBit)
    {X : Word v.k → Word v.n} {Y : Word l → Word v.n}
    {A : Word v.k → Word l → Word v.obs} {f g : Changes v.n v.t}
    (c : (trial r X Y A f g).Good)
    (R : Word v.k → Word l → Fin v.t → Option (Word (v.m+a.toNat)))
    (w : ∀ i j l, R i j l = if f l (X i)+g l (Y j) = X i+Y j then none
      else some (r.eval (f l (X i)+g l (Y j))))
    (T : Word l → Word v.obs → (Fin v.t → Option (Word (v.m+a.toNat))) →
      Word (v.m+a.toNat) → ℝ)
    (t : ∀ j u b z, 0 ≤ T j u b z ∧ T j u b z ≤ 1) :
    avg (fun i => avg fun j =>
      T j (A i j) (R i j) (r.eval (X i+Y j)) - avg (T j (A i j) (R i j))) ≤ v.eps := by
  let q := trial r X Y A f g
  have obs (i j) : A i j = (q.label i j).1 := (q.label_fits i j).2.1
  have e (i j) : R i j = q.disclosed j (q.label i j) := by
    funext l
    rw [w]
    exact (c.answers i j l).symm
  have b := c.test_law bit (fun z => T z.1 z.2.1 (q.disclosed z.1 z.2))
    (fun _ _ => t _ _ _ _)
  refine le_trans (le_of_eq (Avg.cong fun i => Avg.cong fun j => ?_)) b
  rw [obs,e]
  rfl

end PolylogExtractors.Expanded

end
