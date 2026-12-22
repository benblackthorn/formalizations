module

public import PEJointChangesComparison

public section
noncomputable section

/-! # Crossings and the exceptional pairs -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem spread_abs (q : Experiment) (x : Word q.p.k) (y : Word q.ky) :
    ∑ s : q.Ω, |q.cent s x y| ≤ 2 := by
  trans ∑ s : q.Ω, ((if q.seedAt (q.main x y) = s then (1:ℝ) else 0)+q.prob s.val)
  · refine sum_le_sum fun i _ => ?_
    rw [cent,diff,seedAt,abs_le]
    have j := q.prob_nn i.val
    split <;> constructor <;> linarith
  rw [sum_add_distrib,q.sum_prob]
  simp
  norm_num

theorem cross_count (h : q.Good) (a : q.Label) (z : Word q.p.k) (y : Word q.ky) :
    (univ.filter (fun x => q.crossing a (x,z) y)).card ≤ q.p.t := by
  let f (i : q.Active a) := q.rival i.val z y
  refine le_trans ?_ ((card_image_le (f := f) (s := univ)).trans ?_)
  · apply card_le_card_of_injOn (fun x => q.main x y)
    · intro x b
      obtain ⟨i,e⟩ := (mem_filter.mp b).2
      exact mem_image.mpr ⟨i,mem_univ _,e⟩
    exact fun x _ t _ e => h.injX (add_right_cancel e)
  rw [card_univ]
  exact q.participation _

theorem crossing_eq {a : q.Label} {s : q.Ω} {e : q.Pair} {y : Word q.ky}
    (g : q.agrees a e.2 y) (h : q.crossing a e y) (f : q.fresh a s) :
    q.cent s e.1 y = -q.prob s.val := by
  obtain ⟨i,d⟩ := h
  have t := (((q.match_label _ _ _).mp g).2.2 i).2
  rw [d] at t
  have n : q.seedAt (q.main e.1 y) ≠ s :=
    fun r => f i.val _ (q.entry a i) (r.symm.trans t)
  unfold cent diff
  unfold seedAt at n
  rw [ite_eq_right n,zero_sub]

/-- Product of centered indicators for a consistent ordered pair in one bucket. -/
@[expose] def rawPair (q : Experiment) (a : q.Label) (s : q.Ω)
    (e : q.Pair) (y : Word q.ky) :=
  if q.together a s e ∧ q.both a e y then q.cent s e.1 y * q.cent s e.2 y else 0

/-- Contribution of the ordered pairs excluded from the graph estimate. -/
@[expose] def exceptionalPair (q : Experiment) (a : q.Label) (s : q.Ω)
    (e : q.Pair) (y : Word q.ky) :=
  if q.fresh a s then q.rawPair a s e y -
    (if e ∈ q.graph a s then q.pairScore a s e y else 0) else 0

theorem leftover (q : Experiment) (a : q.Label) (s : q.Ω) (e : q.Pair)
    (y : Word q.ky) :
    q.exceptionalPair a s e y =
      if q.fresh a s ∧ q.together a s e ∧ q.both a e y ∧
        (e.1 = e.2 ∨ q.crossing a e y) then q.cent s e.1 y * q.cent s e.2 y else 0 := by
  simp only [exceptionalPair,rawPair,edge,pairScore]
  by_cases g : q.fresh a s
  · by_cases t : q.together a s e
    · by_cases b : q.both a e y
      · by_cases i : e.1 = e.2 <;> by_cases j : q.crossing a e y <;> simp [g,t,b,i,j]
      simp [b]
    simp [t]
  simp [g]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Expanding the centered square by its two contributing points -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem eligible_iff (q : Experiment) (a : q.Label) (y : Word q.ky) (x : Word q.p.k) (z : q.Cell) :
    q.eligible ((y,a),z) x ↔ x ∈ q.bucket a z ∧ q.agrees a x y := by
  simp only [eligible,bucket,mem_filter,mem_univ,true_and]
  tauto

theorem hit_iff (q : Experiment) (s : q.Ω) (x : Word q.p.k) (y : Word q.ky) :
    q.S (q.X x + q.Y y) = s.val ↔ q.pull (q.G (q.main x y)) = s :=
  ⟨fun g => Subtype.ext g,fun h => congrArg Subtype.val h⟩

/-- Centered seed indicator on the points in a given cell consistent with the label. -/
@[expose] def point (q : Experiment) (a : q.Label) (y : Word q.ky)
    (z : q.Cell) (x : Word q.p.k) :=
  if x ∈ q.bucket a z ∧ q.agrees a x y then q.cent z.1 x y else 0

/-- Difference between the actual hits and their predicted count in a cell. -/
@[expose] def gap (q : Experiment) (r : q.Row) (z : q.Cell) :=
  q.Z (r,z) - q.prob z.1.val * q.W (r,z)

theorem gap_eq (q : Experiment) (a : q.Label) (y : Word q.ky) (z : q.Cell) :
    q.gap (y,a) z = ∑ x, q.point a y z x := by
  simp only [gap,Z,W,Nat.card_eq_fintype_card,Fintype.card_subtype,
    ← sum_boole,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [eligible_iff,hit_iff,point,cent,diff]
  by_cases h : x ∈ q.bucket a z ∧ q.agrees a x y <;> simp [h]

theorem products (q : Experiment) (a : q.Label) (y : Word q.ky) (z : q.Cell) :
    q.gap (y,a) z ^ 2 =
      ∑ e : q.Pair, q.point a y z e.1 * q.point a y z e.2 := by
  rw [q.gap_eq,sq,sum_mul_sum,Fintype.sum_prod_type]

theorem same_value (q : Experiment) (a : q.Label) (y : Word q.ky)
    (s : q.Ω) (e : q.Pair) :
    (∑ c, q.point a y ⟨s,c⟩ e.1 * q.point a y ⟨s,c⟩ e.2) = q.rawPair a s e y := by
  rw [sum_eq_single_of_mem (show Word (q.l-q.p.d) from q.hash s.val (q.X e.1)) (mem_univ _)]
  · unfold point rawPair
    split_ifs <;> first | ring1 | (simp only [together,both,locate] at *; tauto)
  · intro c _ k
    have d : e.1 ∉ q.bucket a ⟨s,c⟩ := fun t => k (member t).2.1.symm
    simp [point,d]

theorem by_pair (q : Experiment) (a : q.Label) (y : Word q.ky) (s : q.Ω) :
    (∑ c, q.gap (y,a) ⟨s,c⟩ ^ 2) = ∑ e : q.Pair, q.rawPair a s e y := by
  simp only [q.products]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => q.same_value a y s e

/-- Sum of the retained ordered pair contributions on fresh seeds. -/
@[expose] def rest (q : Experiment) (a : q.Label) (s : q.Ω) (y : Word q.ky) :=
  if q.fresh a s then ∑ e ∈ q.graph a s, q.pairScore a s e y else 0

theorem all_pairs (q : Experiment) (a : q.Label) (y : Word q.ky) (s : q.Ω) :
    (if q.fresh a s then (∑ c, q.gap (y,a) ⟨s,c⟩ ^ 2) else 0) =
      (∑ e : q.Pair, q.exceptionalPair a s e y) + q.rest a s y := by
  rw [q.by_pair]
  by_cases g : q.fresh a s
  · simp only [exceptionalPair,rest,ite_eq_left g,sum_sub_distrib,← sum_filter,
      filter_mem_eq_inter,univ_inter,sub_add_cancel]
  simp [exceptionalPair,rest,g]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Degree and label costs for both moments -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Error term used in the weighted second moment bound. -/
@[expose] def rent (q : Experiment) :=
  4*q.shapes*(2^q.p.d*2^q.p.d)/(q.p.δ^2*2^q.p.m)

theorem rent_nn (q : Experiment) : 0 ≤ q.rent := by
  have h := q.shape_pos
  unfold rent
  positivity

theorem cap_min (q : Experiment) (s : q.p.Code) :
    (2:ℝ)^q.p.m ≤ 2^q.p.d * q.capacity s := by
  rw [capacity,width,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold l; omega)

theorem all_labels (q : Experiment) :
    avg q.extent ≤ q.base * q.shapes := by
  rw [avg,← Nat.card_eq_fintype_card,base]
  exact (div_le_div_of_nonneg_right q.appearances q.label_pos.le).trans_eq
    (by ring)

theorem shapes_bound (q : Experiment) :
    q.shapes ≤ 2^(q.p.obs+(q.p.d+1)*q.p.t) := by
  have s : (Nat.card q.Ω:ℝ) ≤ 2^q.p.d := by exact_mod_cast q.seeds_le
  rw [shapes,pow_add,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [pow_succ]
  linarith [one_le_pow₀ (n := q.p.d) (show (1:ℝ) ≤ 2 by norm_num)]

theorem Good.strong_increments (h : q.Good) :
    2 + (q.p.obs+(q.p.d+1)*q.p.t) + 2*q.p.d + q.p.m/4 + 14*q.p.u ≤ q.p.m ∧
    2 + 2*(q.p.obs+(q.p.d+1)*q.p.t) + 2*q.p.d + (2*q.p.b+q.p.t) + 4*q.p.t + 1 + 14*q.p.u ≤
      q.p.a₀ := by
  have a := q.p.basic
  have b := h.scale.width
  have r := h.scale.room
  have g := h.scale.sizes
  have t : q.p.t ≤ q.p.d*q.p.t := Nat.le_mul_of_pos_left _ (by omega)
  have eqn : q.p.a₀ = 32*(q.p.d*q.p.t)+32*q.p.d := by
    unfold JointChanges.Plan.a₀ JointChanges.Plan.e; ring
  rw [eqn] at r ⊢
  simp only [Nat.add_mul,Nat.one_mul]
  unfold JointChanges.Plan.u at *
  omega

end PolylogExtractors.Expanded.Experiment

end

/-! ## Summing the sparse and dense graph costs -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem sparse_negligible (h : q.Good) :
    q.rent * 2^(q.p.m/4) ≤ q.p.δ^12 := by
  rw [rent,δ]
  field_simp
  apply le_trans (b := (4:ℝ)*2^(q.p.obs+(q.p.d+1)*q.p.t) *
    (2^q.p.d*2^q.p.d) * 2^(q.p.m/4) * (2^q.p.u)^14)
  · have g := q.shape_pos
    rw [mul_right_comm _ (((2:ℝ)^q.p.u)^14)]
    gcongr
    · exact q.shapes_bound
    exact (sq _).le
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  simp only [← pow_add]
  have i := h.strong_increments
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem dense_negligible (h : q.Good) :
    q.rent * (q.base*q.shapes*q.fee) ≤ q.p.δ^12 := by
  have g := q.shape_pos
  have l := q.base_pos
  rw [rent,fee,δ]
  field_simp
  apply le_trans (b := (4:ℝ)*(2^(q.p.obs+(q.p.d+1)*q.p.t))^2 *
    (2^q.p.d)^2 * (2^q.p.u)^14 * 2^(q.p.m+(2*q.p.b+q.p.t)) * 2^(4*q.p.t)*2)
  · gcongr
    · exact q.shapes_bound
    exact h.row_upper
  rw [show (4:ℝ) = 2^2 by norm_num,mul_assoc _ ((2:ℝ)^(4*q.p.t)) 2,← pow_succ]
  simp only [← pow_mul,← pow_add]
  have i := h.strong_increments
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Good.strong_payment (h : q.Good) :
    q.rent*(2^(q.p.m/4)+q.base*q.shapes*q.fee) ≤ q.p.δ^11 := by
  rw [mul_add]
  have a : q.p.δ ≤ 1/2 := by linarith only [h.scale.smaller]
  linarith only [sparse_negligible h,dense_negligible h,mul_le_mul_of_nonneg_right a
    (pow_nonneg q.p.precision.le 11)]

end PolylogExtractors.Expanded.Experiment

end

/-! ## The entropy and variance reserves on retained rows -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem Basic.reserve (h : q.Basic) :
    (2:ℝ)^(q.p.m-3*q.p.u) ≤ q.p.δ * (q.p.δ*q.base) := by
  have i := h.scale.width
  have j := h.scale.sizes
  have b := q.p.basic
  have t : 1 ≤ q.p.u := by unfold JointChanges.Plan.u; omega
  have u : (2:ℝ)^(q.p.m-3*q.p.u) * 2^q.p.u * 2^q.p.u * 2 ≤ 2^q.p.m := by
    rw [← pow_add,← pow_add,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have a := mul_le_mul h.lam_lower h.band.1 (by positivity) q.lam_pos.le
  rw [count_cells] at a
  rw [JointChanges.Plan.δ,one_div,le_inv_mul_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
  linarith only [u,a]

theorem Basic.cut_mean (h : q.Basic) {r : q.Row} (f : q.funded r.2) (g : q.large r) :
    q.p.δ^2/2 ≤ q.mean r := by
  rw [mean,le_div_iff₀ q.cell_pos]
  apply le_trans _ (label_weight f g)
  rw [← count_cells]
  have c := mul_le_mul_of_nonneg_right h.lam_lower q.cell_pos.le
  linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg q.p.δ)]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Centers on single indices before imposing row cuts -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- First indices passing the reported hash constraints and trimming at their own seed cell. -/
@[expose] def selected (q : Experiment) (a : q.Label) (s : q.Ω) :=
  univ.filter fun x => x ∈ q.bucket a (q.locate s (q.X x))

theorem single_gap (q : Experiment) (a : q.Label) (s : q.Ω) (x : Word q.p.k) (y : Word q.ky) :
    (∑ c, q.point a y (s,c) x) =
      if x ∈ q.selected a s ∧ q.agrees a x y then q.cent s x y else 0 := by
  rw [sum_eq_single_of_mem (show Word (q.l-q.p.d) from q.hash s.val (q.X x)) (mem_univ _)]
  · have m : x ∈ q.selected a s ↔ x ∈ q.bucket a (q.locate s (q.X x)) :=
      ⟨fun t => (mem_filter.mp t).2, fun t => mem_filter.mpr ⟨mem_univ _,t⟩⟩
    by_cases b : x ∈ q.selected a s <;>
      simp only [point,← show x ∈ q.selected a s ↔
        x ∈ q.bucket a (s,q.hash s.val (q.X x)) from m,b]
  intro c _ g
  exact ite_eq_right (fun b => g (member b.1).2.1.symm)

theorem sum_gap (q : Experiment) (a : q.Label) (s : q.Ω) (y : Word q.ky) :
    (∑ c, q.gap (y,a) (s,c)) =
      ∑ x ∈ q.selected a s, if q.agrees a x y then q.cent s x y else 0 := by
  simp only [q.gap_eq]
  rw [sum_comm]
  simp only [q.single_gap,ite_and,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem selected_le (q : Experiment) (a : q.Label) (s : q.Ω) :
    ((q.selected a s).card:ℝ) ≤ q.extent a := by
  rw [extent,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact Nat.cast_le.mpr (card_le_card fun _ hx =>
    mem_filter.mpr ⟨mem_univ _,(member (mem_filter.mp hx).2).1⟩)

theorem compare_single (h : q.Good) (a : q.Label) (s : q.Ω)
    {W : Word q.ky → ℝ} (w : Weight W) :
    |avg (fun y => W y * ∑ c, q.gap (y,a) (s,c))| ≤
      2^(q.p.m/4) + q.extent a*q.fee := by
  let F := fun y (_ : Others () → Word q.p.e) => W y
  have b (r : Word q.p.n) :
      (((q.selected a s).filter fun x => q.X x = r).card:ℝ) ≤ 1 := by
    rw [Nat.cast_le_one]
    exact card_le_one.mpr fun _ hz _ ht =>
      h.injX ((mem_filter.mp hz).2.trans (mem_filter.mp ht).2.symm)
  have e := h.comparison a s (fun _ _ : Unit => True) () (fun _ => trivial) (by simp)
    F (fun _ _ => w _) (q.selected a s) (fun x _ => x)
    (fun _ _ _ _ _ => Subsingleton.elim _ _) zero_le_one b
  rw [mul_one] at e
  refine le_trans (le_of_eq ?_) (e.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (q.selected_le _ _) q.fee_nn)))
  simp only [sum_gap,mul_sum,Avg.sum]
  congr 1
  refine sum_congr rfl fun x _ => Avg.cong fun y => ?_
  by_cases g : q.agrees a x y
  · have v := ((q.match_label _ _ _).mp g).2.2
    simp [tap,g,safe,fun i => (v i).1,F,cent]
  simp [tap,g]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Summing a uniform comparison over all names and labels -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem Good.strong_charge (h : q.Good) (f : q.Label → q.Ω → Word q.ky → ℝ)
    (b : ∀ a s, |avg (f a s)| ≤ q.rent/2^q.p.d*(2^(q.p.m/4)+q.extent a*q.fee)) :
    |avg (fun y => avg fun a => ∑ s, f a s y)| ≤ q.p.δ^11 := by
  rw [Avg.interchange]
  apply (Avg.abs_le _).trans
  have u (a) : |avg (fun y => ∑ s, f a s y)| ≤
      q.rent*(2^(q.p.m/4)+q.extent a*q.fee) := by
    rw [Avg.sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun s _ => b a s).trans
    rw [sum_const,card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,← mul_assoc]
    have c : (Nat.card q.Ω:ℝ) ≤ 2^q.p.d := by exact_mod_cast q.seeds_le
    have d : 0 ≤ q.extent a := Nat.cast_nonneg _
    have j := q.fee_nn
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e := q.rent_nn
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  apply (Avg.mono u).trans
  rw [Avg.cmul,Avg.add,Avg.const,Avg.mulc]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right q.all_labels q.fee_nn)) q.rent_nn) h.strong_payment

theorem Good.single_fee (h : q.Good) : 1/(Nat.card q.Cell:ℝ) ≤ q.rent / 2^q.p.d := by
  have p := q.cell_pos
  have a : (1:ℝ) ≤ q.shapes :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have u := q.p.precision
  have b : q.p.δ^2 ≤ 1 := pow_le_one₀ u.le q.p.tiny
  have d : (1:ℝ) ≤ 2^q.p.d := one_le_pow₀ (by norm_num)
  rw [rent]
  field_simp
  nlinarith only [mul_le_mul b h.band.1 (by positivity) zero_le_one,
    mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le a d) p.le,p]

end PolylogExtractors.Expanded.Experiment

end

/-! # Signed first moment with every row and name weight -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- The label and row pass their mass cutoffs and the seed is unreported. -/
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

/-- Centered seed indicator restricted to fresh seeds and selected indices agreeing with the
label. -/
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

/-- Allowance `4t/2^d` for changes crossing the first argument. -/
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

/-- Reciprocal row size, set to zero if either mass cutoff fails. -/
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

/-- Weight the test by the seed slope and inverse mean occupancy on retained rows. -/
@[expose] def linearWeight (q : Experiment) (Q : q.Row → q.Ω → ℝ) (r : q.Row) (s : q.Ω) :=
  q.factor r * Nat.card q.Cell * (Q r s * q.slope s)

/-- Weighted centered cell count contributed by the linear term of the diagonal estimate. -/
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

/-- Predicted occupancy if surviving indices receive the designated seed with its reference
probability. -/
@[expose] def prediction (q : Experiment) (z : q.Trial) :=
  q.prob z.2.1.val * q.W z

/-- Mean row occupancy multiplied by one plus the seed bias. -/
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
