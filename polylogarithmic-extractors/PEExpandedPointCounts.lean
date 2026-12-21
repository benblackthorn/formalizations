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
/-- Real weight depending on the row index, the report and a seed. -/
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
