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
