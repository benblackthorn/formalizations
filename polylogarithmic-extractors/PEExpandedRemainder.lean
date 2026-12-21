module

public import PEExpandedSumFee

public section
noncomputable section

/-! # Signed first moment with every row and name weight -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

@[expose] def enabled (q : Experiment) (r : q.Row) (s : q.Ω) :=
  q.funded r.2 ∧ q.large r ∧ q.fresh r.2 s

theorem root_gap (q : Experiment) (r : q.Row) (z : q.Cell) :
    Real.sqrt (q.mean r) * q.U (r,z) =
      if q.enabled r z.1 then q.gap r z else 0 := by
  by_cases g : q.live r z
  · have p := Real.sqrt_pos.mpr (div_pos g.pos q.cell_pos)
    rw [U,ite_eq_left g,ite_eq_left (show q.enabled r z.1 from g)]
    exact mul_div_cancel₀ _ p.ne'
  rw [U,ite_eq_right g,ite_eq_right (show ¬q.enabled r z.1 from g),mul_zero]

theorem gap_avg (q : Experiment) (Q : q.Row → q.Ω → ℝ) (r : q.Row) :
    avg (fun z : q.Cell => Q r z.1 * Real.sqrt (q.mean r) * q.U (r,z)) =
      ∑ s, 1/(Nat.card q.Cell:ℝ) * ((if q.enabled r s then Q r s else 0) *
        ∑ c, q.gap r (s,c)) := by
  simp only [avg,mul_assoc,root_gap,Fintype.sum_prod_type]
  rw [sum_div]
  refine sum_congr rfl fun s _ => ?_
  by_cases g : q.enabled r s
  · simp only [ite_eq_left g,← mul_sum,Nat.card_eq_fintype_card]
    ring
  simp [g]

theorem Good.strong_first (h : q.Good) (Q : q.Row → q.Ω → ℝ)
    (b : ∀ r s, |Q r s| ≤ 1) :
    |avg (fun z : q.Trial => Q z.1 z.2.1 * Real.sqrt (q.mean z.1) * q.U z)| ≤ q.p.δ^11 := by
  rw [Avg.product]
  simp only [q.gap_avg]
  rw [Avg.product]
  apply h.strong_charge (fun a s y => 1/(Nat.card q.Cell:ℝ) *
    ((if q.enabled (y,a) s then Q (y,a) s else 0) * ∑ c, q.gap (y,a) (s,c)))
  intro a s
  have p := q.cell_pos
  have w : Weight (fun y => if q.enabled (y,a) s then Q (y,a) s else 0) := by
    intro y
    dsimp only
    split
    · exact b _ _
    norm_num
  rw [Avg.cmul,abs_mul,abs_of_pos (one_div_pos.mpr p)]
  exact mul_le_mul h.single_fee (compare_single h a s w) (abs_nonneg _)
    (by have := q.rent_nn; positivity)

theorem Good.first (h : q.Good) (Q : q.Row → q.Ω → ℝ)
    (b : ∀ r s, |Q r s| ≤ 1) :
    |avg (fun z : q.Trial => Q z.1 z.2.1 * Real.sqrt (q.mean z.1) * q.U z)| ≤ q.p.δ^3 :=
  (h.strong_first Q b).trans (pow_le_pow_of_le_one q.p.precision.le q.p.tiny (by decide))

end PolylogExtractors.Expanded.Experiment

end

/-! ## Preserving the signed seed bias on the diagonal -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Coefficient of the centered indicator in the exact diagonal identity. -/
@[expose] def slope (q : Experiment) (s : q.Ω) : ℝ := 1 - 2*q.prob s.val

theorem slope_le (q : Experiment) (s : q.Ω) : |q.slope s| ≤ 1 := by
  rw [slope,abs_le]
  constructor <;> linarith only [q.prob_nn s.val,q.prob_le s]

@[expose] def linear (q : Experiment) (a : q.Label) (s : q.Ω) (z : Word q.p.k) (y : Word q.ky) :=
  if q.fresh a s ∧ z ∈ q.selected a s ∧ q.agrees a z y then q.cent s z y else 0

theorem linear_sum (q : Experiment) (a : q.Label) (s : q.Ω) (y : Word q.ky) :
    (∑ z, q.linear a s z y) = if q.fresh a s then ∑ c, q.gap (y,a) (s,c) else 0 := by
  rw [q.sum_gap]
  by_cases b : q.fresh a s
  · simp only [linear,ite_true,b,true_and,ite_and,← sum_filter,
      filter_mem_eq_inter,univ_inter]
  simp [linear,b]

theorem diagonal (q : Experiment) (a : q.Label) (s : q.Ω) (z : Word q.p.k) (y : Word q.ky) :
    q.exceptionalPair a s (z,z) y ≤ q.slope s * q.linear a s z y +
      (if q.label z y = a then q.prob s.val else 0) := by
  have e : q.together a s (z,z) ↔ z ∈ q.selected a s :=
    ⟨fun w => mem_filter.mpr ⟨mem_univ _,w.1⟩,fun w =>
       ⟨(mem_filter.mp w).2,(mem_filter.mp w).2⟩⟩
  rw [q.leftover,e,linear]
  simp only [both,and_self,true_or,and_true]
  by_cases d : q.fresh a s ∧ z ∈ q.selected a s ∧ q.agrees a z y
  · have b := (q.fitted _ _ _).mp ⟨(member (e.mpr d.2.1).1).1,d.2.2⟩
    rw [ite_eq_left d,ite_eq_left d,ite_eq_left b,slope,cent,diff]
    split <;> linarith only [sq_nonneg (q.prob s.val)]
  rw [ite_eq_right d,ite_eq_right d,mul_zero,zero_add]
  split
  · exact q.prob_nn _
  exact le_rfl

end PolylogExtractors.Expanded.Experiment

end

/-! ## The cost of changes that cross the first argument -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

@[expose] def tax (q : Experiment) : ℝ := 4*q.p.t / 2^q.p.d

theorem tax_nn (q : Experiment) : 0 ≤ q.tax := by unfold tax; positivity

theorem Good.tax_bound (h : q.Good) : q.tax ≤ q.p.δ := by
  have r := h.scale.count
  have b := q.p.basic
  have j := h.scale.width
  have v : 4*(q.p.t:ℝ) ≤ 2^(q.p.B+2) := by rw [pow_add]; linarith
  rw [tax,δ,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right v (by positivity)).trans
  rw [← pow_add]
  unfold JointChanges.Plan.u at *
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cross_bound (h : q.Good) (a : q.Label) (x z : Word q.p.k) (y : Word q.ky)
    {W : q.Ω → ℝ} (w : ∀ i, 0 ≤ W i ∧ W i ≤ 1) (e : x ≠ z) :
    ∑ s, W s * q.exceptionalPair a s (x,z) y ≤
      if q.crossing a (x,z) y then 4/2^q.p.d else 0 := by
  by_cases g : q.crossing a (x,z) y
  · rw [ite_eq_left g]
    trans ∑ s : q.Ω, 2/2^q.p.d * |q.cent s z y|
    · refine sum_le_sum fun i _ => ?_
      rw [q.leftover]
      split
      · next v =>
        rw [crossing_eq v.2.2.1.2 g v.1]
        refine (le_abs_self _).trans ?_
        rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (q.prob_nn _),abs_of_nonneg (w _).1]
        apply le_trans (mul_le_of_le_one_left (mul_nonneg (q.prob_nn _) (abs_nonneg _)) (w i).2)
        exact mul_le_mul_of_nonneg_right (h.light i) (abs_nonneg _)
      rw [mul_zero]
      positivity
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (q.spread_abs z y) (by positivity)) ?_
    exact le_of_eq (by ring)
  simp [q.leftover,e,g]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Summing the diagonal and crossing terms -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

variable {W : q.Ω → ℝ}

theorem per_second (h : q.Good) (a : q.Label) (z : Word q.p.k) (y : Word q.ky)
    (w : ∀ s, 0 ≤ W s ∧ W s ≤ 1) :
    ∑ x, ∑ s, W s * q.exceptionalPair a s (x,z) y ≤
      (∑ s, W s * q.slope s * q.linear a s z y) +
      (if q.label z y = a then q.tax + ∑ s, W s*q.prob s.val else 0) := by
  by_cases b : q.label z y = a
  · let V := ∑ s, W s * (q.slope s * q.linear a s z y + q.prob s.val)
    have t (x : Word q.p.k) :
        ∑ s, W s * q.exceptionalPair a s (x,z) y ≤
        (if x = z then V else 0) + (if q.crossing a (x,z) y then 4/2^q.p.d else 0) := by
      by_cases e : x = z
      · subst x
        rw [ite_eq_left rfl]
        refine le_add_of_le_of_nonneg (sum_le_sum ?_) (by split <;> positivity)
        intro s _
        have u := q.diagonal a s z y
        rw [ite_eq_left b] at u
        exact mul_le_mul_of_nonneg_left u (w s).1
      rw [ite_eq_right e,zero_add]
      exact cross_bound h a x z y w e
    apply (sum_le_sum fun x _ => t x).trans
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← sum_filter,sum_const,
      nsmul_eq_mul,ite_eq_left b]
    have v : ((univ.filter (fun x => q.crossing a (x,z) y)).card:ℝ) ≤ q.p.t :=
      Nat.cast_le.mpr (cross_count h a z y)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right v (by positivity))).trans ?_
    simp only [V,mul_add,← mul_assoc,sum_add_distrib,tax]
    exact le_of_eq (by ring)
  have u (s : q.Ω) : q.linear a s z y = 0 := by
    apply ite_eq_right
    exact fun m => b ((q.fitted _ _ _).mp
      ⟨(member (mem_filter.mp m.2.1).2).1,m.2.2⟩)
  simp only [ite_eq_right b,u,mul_zero,sum_const_zero,add_zero]
  apply le_of_eq
  refine sum_eq_zero fun x _ => sum_eq_zero fun i _ => ?_
  rw [q.leftover]
  rw [ite_eq_right (fun w => b ((q.fitted _ _ _).mp
    ⟨(member w.2.1.2).1,w.2.2.1.2⟩)),mul_zero]

theorem aggregate (h : q.Good) (a : q.Label) (y : Word q.ky)
    (w : ∀ s, 0 ≤ W s ∧ W s ≤ 1) :
    ∑ s, W s * ∑ e : q.Pair, q.exceptionalPair a s e y ≤
      (∑ s, W s * q.slope s * (if q.fresh a s then ∑ c, q.gap (y,a) (s,c) else 0)) +
      q.N (y,a)*(q.tax + ∑ s, W s*q.prob s.val) := by
  simp only [mul_sum]
  rw [sum_comm,Fintype.sum_prod_type,sum_comm]
  apply (sum_le_sum fun z _ => per_second h a z y w).trans
  rw [sum_add_distrib,sum_comm,counted,sum_mul]
  apply add_le_add
  · simp only [← mul_sum,q.linear_sum,le_refl]
  exact le_of_eq (sum_congr rfl fun z _ => by split <;> simp)

end PolylogExtractors.Expanded.Experiment

end

/-! ## Normalization on rows kept in the comparison -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

@[expose] def factor (q : Experiment) (r : q.Row) :=
  if q.funded r.2 ∧ q.large r then 1 / q.N r else 0

theorem factor_ok (q : Experiment) (r : q.Row) :
    0 ≤ q.factor r ∧ q.factor r*q.N r ≤ 1 ∧
      q.factor r*(q.p.δ*q.bar r.2) ≤ 1 := by
  rw [factor]
  split
  · next h =>
    have p : 0 < q.N r := (mul_pos (precision _) h.1.pos).trans_le h.2
    have n := div_nonneg zero_le_one p.le
    have l := div_mul_cancel₀ 1 p.ne'
    exact ⟨n,l.le,(mul_le_mul_of_nonneg_left h.2 n).trans l.le⟩
  norm_num

theorem Good.bounded_factor (h : q.Good) (r : q.Row) :
    q.factor r*Nat.card q.Cell*(q.p.δ^2/2) ≤ 1 := by
  rw [factor]
  split
  · next e =>
    have p : 0 < q.N r := (mul_pos (precision _) e.1.pos).trans_le e.2
    have b := (le_div_iff₀ q.cell_pos).mp (h.cut_mean e.1 e.2)
    rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,div_le_iff₀ p,one_mul,mul_comm]
    exact b
  norm_num

theorem scaled_cell (q : Experiment) (r : q.Row) (z : q.Cell) :
    q.U (r,z) ^ 2 / (Nat.card q.Cell) =
      q.factor r * (if q.fresh r.2 z.1 then q.gap r z ^ 2 else 0) := by
  by_cases h : q.live r z
  · rw [U,ite_eq_left h,div_pow,mean,
      Real.sq_sqrt (div_nonneg (q.N_nn _) q.cell_pos.le),
      factor,ite_eq_left ⟨h.1,h.2.1⟩,ite_eq_left (show q.fresh r.2 z.1 from h.2.2),gap]
    have n := h.pos
    have p := q.cell_pos
    field_simp
  rw [U,ite_eq_right h,factor]
  split
  · next d =>
    rw [ite_eq_right (show ¬q.fresh r.2 z.1 from fun u => h ⟨d.1,d.2,u⟩)]
    simp
  simp

theorem cell_average (q : Experiment) (W : q.Ω → ℝ) (y : Word q.ky) (a : q.Label) :
    avg (fun z : q.Cell => W z.1 * q.U ((y,a),z) ^ 2) =
      q.factor (y,a) * ((∑ s, W s * ∑ e : q.Pair, q.exceptionalPair a s e y) +
          ∑ s, W s * q.rest a s y) := by
  rw [avg,← Nat.card_eq_fintype_card,sum_div,Fintype.sum_prod_type]
  simp only [mul_div_assoc,q.scaled_cell]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add,← q.all_pairs]
  by_cases g : q.fresh a i
  · simp only [ite_eq_left g,← mul_sum]
    ring
  simp [g]

end PolylogExtractors.Expanded.Experiment

end

/-! ## The linear correction from diagonal pairs -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

@[expose] def linearWeight (q : Experiment) (Q : q.Row → q.Ω → ℝ) (r : q.Row) (s : q.Ω) :=
  q.factor r * Nat.card q.Cell * (Q r s * q.slope s)

@[expose] def correction (q : Experiment) (Q : q.Row → q.Ω → ℝ) (z : q.Trial) :=
  q.linearWeight Q z.1 z.2.1 * Real.sqrt (q.mean z.1) * q.U z

theorem correction_avg (q : Experiment) (Q : q.Row → q.Ω → ℝ) (r : q.Row) :
    avg (fun z => q.correction Q (r,z)) =
      q.factor r * ∑ s, Q r s * q.slope s * (if q.fresh r.2 s then ∑ c, q.gap r (s,c) else 0) := by
  unfold correction
  rw [gap_avg,mul_sum]
  have p := q.cell_pos
  refine sum_congr rfl fun s _ => ?_
  by_cases e : q.funded r.2 ∧ q.large r
  · simp only [linearWeight,enabled,e.1,e.2,true_and]
    by_cases g : q.fresh r.2 s
    · rw [ite_eq_left g,ite_eq_left g]
      field_simp
    simp [g]
  have f : ¬q.enabled r s := fun h => e ⟨h.1,h.2.1⟩
  rw [ite_eq_right f,factor,ite_eq_right e]
  ring

theorem Good.correction_le (h : q.Good) {Q : q.Row → q.Ω → ℝ}
    (w : ∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 1) :
    |avg (q.correction Q)| ≤ 2*q.p.δ := by
  have p := q.p.precision
  have b (r s) : |q.linearWeight Q r s * (q.p.δ^2/2)| ≤ 1 := by
    have f := (q.factor_ok r).1
    have g := (w r s).1
    rw [linearWeight,abs_mul,abs_mul,abs_mul (Q r s),abs_of_nonneg (by positivity : 0 ≤ q.p.δ^2/2),
      abs_of_nonneg (by positivity : 0 ≤ q.factor r * Nat.card q.Cell),abs_of_nonneg g]
    apply le_trans _ (h.bounded_factor r)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul (w r s).2 (q.slope_le s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have a := h.first _ b
  have e (z : q.Trial) : q.linearWeight Q z.1 z.2.1 * (q.p.δ^2/2) *
      Real.sqrt (q.mean z.1) * q.U z = q.correction Q z * (q.p.δ^2/2) := by
    rw [correction]; ring
  simp only [e,Avg.mulc,abs_mul,abs_of_pos (show 0 < q.p.δ^2/2 by positivity)] at a
  apply le_of_mul_le_mul_right _ (show 0 < q.p.δ^2/2 by positivity)
  exact a.trans_eq (by ring)

end PolylogExtractors.Expanded.Experiment

end

/-! ## Weights on uncrossed edges -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem weighted_rest (h : q.Good) {Q : q.Row → q.Ω → ℝ} (b : ∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 1)
    (a : q.Label) (s : q.Ω) :
    |avg (fun y => q.factor (y,a) * (Q (y,a) s * q.rest a s y))| ≤
      q.rent/2^q.p.d*(2^(q.p.m/4) + q.extent a*q.fee) := by
  have e := q.rent_nn
  have d : 0 ≤ q.extent a := Nat.cast_nonneg _
  have j := q.fee_nn
  by_cases f : q.funded a
  · by_cases t : q.fresh a s
    · let z := q.p.δ*q.bar a
      have p : 0 < z := mul_pos (precision _) f.pos
      let W := fun y => z*(q.factor (y,a)*Q (y,a) s)
      have w : Weight W := by
        intro y
        obtain ⟨n,_,m⟩ := q.factor_ok (y,a)
        have g := (b (y,a) s).1
        unfold W
        rw [abs_of_nonneg (by positivity),← mul_assoc,mul_comm z]
        exact (mul_le_of_le_one_right (by positivity) (b _ _).2).trans m
      have v := uncrossed h f s w
      simp only [W,mul_assoc,Avg.cmul,abs_mul,abs_of_pos p] at v
      have k : q.degree a s.val ≤ z*(q.rent/2^q.p.d) := by
        have l := q.capacity_pos s.val
        have g := q.shape_pos
        have u := precision q.p
        have c := f.pos
        unfold degree rent z
        field_simp
        rw [mul_comm]
        exact q.cap_min s.val
      simp only [rest,ite_eq_left t]
      apply le_of_mul_le_mul_left _ p
      rw [← mul_assoc z]
      exact v.trans (mul_le_mul_of_nonneg_right k (by positivity))
    simp only [rest,ite_eq_right t,mul_zero,Avg.czero,abs_zero]
    positivity
  simp only [factor,f,false_and,↓reduceIte,zero_mul,Avg.czero,abs_zero]
  positivity

theorem Good.remainder (h : q.Good) {Q : q.Row → q.Ω → ℝ}
    (b : ∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 1) :
    |avg (fun r : q.Row => ∑ s, q.factor r * (Q r s * q.rest r.2 s r.1))| ≤ q.p.δ^3 := by
  rw [Avg.product]
  exact (h.strong_charge (fun a s y => q.factor (y,a) * (Q (y,a) s * q.rest a s y))
    (weighted_rest h b)).trans (pow_le_pow_of_le_one q.p.precision.le q.p.tiny (by decide))

end PolylogExtractors.Expanded.Experiment

end
