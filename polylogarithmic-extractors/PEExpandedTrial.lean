module

public import PEExpandedOrdinary

public section
noncomputable section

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
