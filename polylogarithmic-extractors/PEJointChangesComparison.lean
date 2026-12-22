module

public import PEExpandedGuards

public section
noncomputable section

/-! # Replacing the distinguished seed on a graph of one or two indices -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

variable {ι A : Type} [Fintype ι] [Nonempty A]

/-- Error allowance for replacing one chosen seed in a tuple. -/
@[expose] def fee (q : Experiment) : ℝ := 2^(4*q.p.t)*(2*(1/2^(q.p.a₀)))

theorem fee_nn (q : Experiment) : 0 ≤ q.fee := by unfold fee; positivity

/-- Weighted test on a consistent tuple satisfying the specified separation conditions. -/
@[expose] def tap (q : Experiment) (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
    (u : ι) (F : Word q.ky → (Others u → Word q.p.e) → ℝ)
    (x : ι → Word q.p.k) (y : Word q.ky) :=
  if (∀ v, q.agrees a (x v) y) ∧ q.safe a P x y then
    F y (fun i => q.G (q.main (x i.val) y)) * q.diff s (q.G (q.main (x u) y))
  else 0

theorem tap_le (q : Experiment) (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
    (u : ι) (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))
    (x : ι → Word q.p.k) : Weight (q.tap a s P u F x) := by
  intro y
  unfold tap
  split
  · rw [abs_mul]
    exact (mul_le_mul (v _ _) (q.diff_le _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  simp

/-- Test on raw seed words, with the selected word supplied separately. -/
@[expose] def testAnswer (q : Experiment) (a : q.Label) (s : q.Ω)
    (u : ι) (F : Word q.ky → (Others u → Word q.p.e) → ℝ)
    (y : Word q.ky) (w : q.Raw a u → Word q.p.e) (z : Word q.p.e) : ℝ :=
  (if q.acceptable a u w then F y (fun i => w (.inl i)) else 0) *
  (if q.pull z = s then 1 else 0)

omit [Fintype ι] in
theorem answer_le (q : Experiment) (a : q.Label) (s : q.Ω)
    (u : ι) (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))
    (y : Word q.ky) (w : q.Raw a u → Word q.p.e) :
    Weight (q.testAnswer a s u F y w) := by
  intro z
  unfold testAnswer
  split_ifs <;> simp [v _ _]

theorem transfer (h : q.Basic) (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
    (u : ι) (z : ∀ v, P u v)
    (F : Word q.ky → (Others u → Word q.p.e) → ℝ)
    (x : ι → Word q.p.k) (ix : Function.Injective x) (y : Word q.ky) :
    q.tap a s P u F x y =
      if (∀ v, q.A (x v) y = a.1) ∧ q.markL a x = q.markR (ι := ι) a y ∧
        (∀ j ∈ q.guards a P, q.guardL a x j ≠ q.guardR a y j) ∧
        ∀ i, q.recordL a u x i + q.recordR a u y i ≠ q.X (x u) + q.Y y then
        let T := q.testAnswer a s u F y
          (fun i => q.G (q.recordL a u x i + q.recordR a u y i))
        T (q.G (q.X (x u) + q.Y y)) - avg T
      else 0 := by
  simp only [tap,screens h a P u z x ix y]
  rw [ite_and]
  split
  · unfold testAnswer
    rw [Avg.cmul,q.avg_hit,diff]
    rw [← mul_sub,ite_mul,zero_mul]
    rfl
  rfl

end PolylogExtractors.Expanded.Experiment

end

/-! ## Reconstructing reports for a fixed set of changed arguments -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Subset of indices retained in the observation. -/
abbrev Mask (q : Experiment) := Finset (Fin q.p.t)

/-- Which changes really change the input. -/
@[expose] def changedAt (q : Experiment) (x : Word q.p.k) (y : Word q.ky) : q.Mask :=
  univ.filter fun i => q.rival i x y ≠ q.main x y

/-- Complementary change tests bundled into a single equality. -/
@[expose] def leftMark (q : Experiment) (D : q.Mask) (u : Word q.p.n) :=
  fun i : ↥Dᶜ => u - q.g i.val u

/-- Left displacements on the indices outside the mask. -/
@[expose] def rightMark (q : Experiment) (D : q.Mask) (u : Word q.p.n) :=
  fun i : ↥Dᶜ => q.f i.val u - u

theorem match_mark (q : Experiment) (D : q.Mask) (x : Word q.p.k) (y : Word q.ky) :
    q.changedAt x y = D ↔ q.leftMark D (q.Y y) = q.rightMark D (q.X x) ∧
      ∀ i : ↥D, q.rival i.val x y ≠ q.main x y := by
  constructor
  · intro g
    subst D
    constructor
    · funext i
      apply Eq.symm
      apply (q.split_eq i.val x x y).mpr
      simpa only [changedAt,mem_filter,mem_univ,true_and,not_not] using mem_compl.mp i.property
    intro i
    exact (mem_filter.mp i.property).2
  rintro ⟨l,b⟩
  ext i
  rw [changedAt,mem_filter,and_iff_right (mem_univ i)]
  refine ⟨fun d => by_contra fun k => d ?_,fun g => b ⟨i,g⟩⟩
  exact (q.split_eq i x x y).mp (congrFun l ⟨i,mem_compl.mpr k⟩).symm

/-- Given the change mask and observation, recover the report from the first input
    and the seeds at changed positions. -/
@[expose] def recover (q : Experiment) (D : q.Mask) (i₀ : Word q.p.obs) (u : Word q.p.n)
    (z : ↥D → Word q.p.e) : q.Label :=
  ⟨i₀,fun i => if b : i ∈ D then some (q.locate (q.pull (z ⟨i,b⟩)) (q.f i u)) else none⟩

theorem recover_eq (q : Experiment) {D : q.Mask} {x : Word q.p.k} {y : Word q.ky}
    (g : q.changedAt x y = D) :
    q.recover D (q.A x y) (q.X x) (fun i => q.G (q.rival i.val x y)) = q.label x y := by
  subst D
  refine Prod.ext rfl ?_
  funext i
  by_cases b : q.rival i x y = q.main x y <;> simp [recover,label,changedAt,b,seedAt]

/-- Difference between a test and its independent-seed comparison. -/
@[expose] def contrast (q : Experiment) (T : Word q.p.k → q.Label → q.Ω → ℝ)
    (x : Word q.p.k) (y : Word q.ky) :=
  T x (q.label x y) (q.seedAt (q.main x y)) -
    avg (fun w => T x (q.label x y) (q.pull w))

/-- Test on the retained observations after reconstructing the full report. -/
@[expose] def maskTest (q : Experiment) (D : q.Mask) (i₀ : Word q.p.obs)
    (T : Word q.p.k → q.Label → q.Ω → ℝ)
    (u : Word q.p.n) (z : ↥D → Word q.p.e) (w : Word q.p.e) :=
  T (Function.invFun q.X u) (q.recover D i₀ u z) (q.pull w)

/-- Test as a function of the main seed and the changed seeds for a fixed mask. -/
@[expose] def view (q : Experiment) (D : q.Mask) (i₀ : Word q.p.obs)
    (T : Word q.p.k → q.Label → q.Ω → ℝ) :=
  Tables.changeView q.p.need q.G (fun i : ↥D => q.g i.val)
    (fun i : ↥D => q.f i.val) (q.maskTest D i₀ T)

theorem projected_view (h : q.Basic) (D : q.Mask) (i₀ : Word q.p.obs)
    (T : Word q.p.k → q.Label → q.Ω → ℝ)
    (x : Word q.p.k) (y : Word q.ky) (hx : q.A x y = i₀) :
    (if q.leftMark D (q.Y y) = q.rightMark D (q.X x) then q.view D i₀ T (q.Y y) (q.X x)
      else 0) = if q.changedAt x y = D then q.contrast T x y else 0 := by
  have e : ∀ i : ↥D, q.g i.val (q.Y y) + q.f i.val (q.X x) = q.rival i.val x y :=
    fun _ => add_comm _ _
  have d : q.Y y + q.X x = q.main x y := add_comm _ _
  let z' := q.maskTest D i₀ T (q.X x)
  change (if q.leftMark D (q.Y y) = q.rightMark D (q.X x) then
    if ∀ i : ↥D, q.g i.val (q.Y y) + q.f i.val (q.X x) ≠ q.Y y + q.X x then
      z' (fun i => q.G (q.g i.val (q.Y y) + q.f i.val (q.X x))) (q.G (q.Y y + q.X x)) -
        avg (z' (fun i => q.G (q.g i.val (q.Y y) + q.f i.val (q.X x))))
    else 0 else 0) = _
  simp only [e,d]
  by_cases z : q.changedAt x y = D
  · obtain ⟨m,n⟩ := (q.match_mark _ _ _).mp z
    unfold z' maskTest
    subst i₀
    simp only [z,m,ite_eq_left n,ite_true,Function.leftInverse_invFun h.injX x,q.recover_eq z]
    rfl
  rw [ite_eq_right z]
  split
  · next m => exact ite_eq_right (fun n => z ((q.match_mark _ _ _).mpr ⟨m,n⟩))
  rfl

end PolylogExtractors.Expanded.Experiment

end

/-! ## Two seed comparisons suffice for the counting proof -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset JointChanges.Plan

/-- The first comparison tests a uniform point against the reports. The second tests
    a distinguished point in singletons or ordered pairs, with `P u v` for every `v`. -/
structure Good (q : Experiment) : Prop extends Basic q where
  test_mask (D : q.Mask) (i₀ : Word q.p.obs)
    (T : Word q.p.k → q.Label → q.Ω → ℝ)
    (b : ∀ x a, Weight (T x a)) :
    |avg (fun y => avg fun x => if q.A x y = i₀ then
      if q.changedAt x y = D then q.contrast T x y else 0 else 0)| ≤
      2*(1/2^(q.p.a₀))
  comparison {ι A : Type} [Fintype ι] [Nonempty A]
    (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
    (u : ι) (z : ∀ v, P u v) (l : Fintype.card ι ≤ 2)
    (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))
    (S : Finset A) (x : A → ι → Word q.p.k) (ix : ∀ t ∈ S, Function.Injective (x t))
    {B : ℝ} (b0 : 0 ≤ B)
    (b : ∀ r, ((S.filter (fun t => q.X (x t u) = r)).card:ℝ) ≤ B) :
    |∑ t ∈ S, avg (q.tap a s P u F (x t))| ≤ 2^(q.p.m/4)*B + S.card*q.fee

end PolylogExtractors.Expanded.Experiment

end

/-! ## The graph before the second input is drawn -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Ordered pair of source indices. -/
abbrev Pair (q : Experiment) := Word q.p.k × Word q.p.k

/-- The two indices lie in the same bucket for the specified label and seed. -/
@[expose] def together (q : Experiment) (a : q.Label) (s : q.Ω) (e : q.Pair) :=
  e.1 ∈ q.bucket a (q.locate s (q.X e.1)) ∧ e.2 ∈ q.bucket a (q.locate s (q.X e.1))

/-- Distinct ordered pairs in a common bucket. -/
@[expose] def graph (q : Experiment) (a : q.Label) (s : q.Ω) :=
  univ.filter fun e : q.Pair => q.together a s e ∧ e.1 ≠ e.2

theorem member {a : q.Label} {z : q.Cell} {x : Word q.p.k}
    (h : x ∈ q.bucket a z) : q.inA a x ∧ q.hash z.1.val (q.X x) = z.2 ∧ q.trim a z x :=
  (mem_filter.mp h).2

theorem edge {a : q.Label} {s : q.Ω} {e : q.Pair} :
    e ∈ q.graph a s ↔ q.together a s e ∧ e.1 ≠ e.2 := by
  simp [graph]

theorem incidences {a : q.Label} (f : q.funded a) (s : q.Ω) (x : Word q.p.k) :
    (((q.graph a s).filter (fun e => e.1 = x)).card:ℝ) ≤ q.degree a s.val := by
  refine le_trans (Nat.cast_le.mpr ?_) (degree_bound f (q.locate s (q.X x)))
  apply card_le_card_of_injOn Prod.snd
  · intro e k
    obtain ⟨u,rfl⟩ := mem_filter.mp k
    exact (edge.mp u).1.2
  intro e a v b l
  exact Prod.ext ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm) l

theorem degree_x {a : q.Label} (h : q.Good) (f : q.funded a) (s : q.Ω) (x : Word q.p.n) :
    (((q.graph a s).filter (fun e => q.X e.1 = x)).card:ℝ) ≤ q.degree a s.val := by
  by_cases t : ∃ v, q.X v = x
  · obtain ⟨v,rfl⟩ := t
    simpa only [h.injX.eq_iff] using
      (show (((q.graph a s).filter (fun e => e.1 = v)).card:ℝ) ≤ _ from
        incidences f s v)
  push Not at t
  have e : (q.graph a s).filter (fun e => q.X e.1 = x) = ∅ := by simp [t]
  rw [e,card_empty,Nat.cast_zero]
  exact q.degree_nn _ _

theorem num_edges {a : q.Label} (f : q.funded a) (s : q.Ω) :
    ((q.graph a s).card:ℝ) ≤ q.extent a * q.degree a s.val := by
  let T := univ.filter (q.inA a)
  have t : ∀ e ∈ q.graph a s, e.1 ∈ T := fun e p =>
    mem_filter.mpr ⟨mem_univ _,(member (edge.mp p).1.1).1⟩
  have m := sum_fiberwise_of_maps_to (g := Prod.fst) t (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at m
  rw [← m,extent,Nat.card_eq_fintype_card,Fintype.card_subtype,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => incidences f s x

/-- A crossing in the direction of the pivot. -/
@[expose] def crossing (q : Experiment) (a : q.Label) (e : q.Pair) (y : Word q.ky) :=
  ∃ i : q.Active a, q.rival i.val e.2 y = q.main e.1 y

/-- Both indices give the specified report. -/
@[expose] def both (q : Experiment) (a : q.Label) (e : q.Pair) (y : Word q.ky) :=
  q.agrees a e.1 y ∧ q.agrees a e.2 y

/-- Centered indicator that the seed at the main argument is the specified seed. -/
@[expose] def cent (q : Experiment) (s : q.Ω) (x : Word q.p.k) (y : Word q.ky) :=
  q.diff s (q.G (q.main x y))

/-- Contribution of a consistent ordered pair after excluding crossings. -/
@[expose] def pairScore (q : Experiment) (a : q.Label) (s : q.Ω)
    (e : q.Pair) (y : Word q.ky) :=
  if q.both a e y ∧ ¬q.crossing a e y then q.cent s e.1 y * q.cent s e.2 y else 0

end PolylogExtractors.Expanded.Experiment

end

/-! ## Contribution of uncrossed edges -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Select the first or second endpoint of an ordered pair. -/
@[expose] def ends (q : Experiment) (e : q.Pair) (b : Bool) : Word q.p.k :=
  if b then e.2 else e.1

theorem ends_inj {a : q.Label} {s : q.Ω} {e : q.Pair} (g : e ∈ q.graph a s) :
    Function.Injective (q.ends e) := by
  have j := (edge.mp g).2
  intro b c t
  cases b <;> cases c <;> simp_all only [ends,↓reduceIte,Bool.false_eq_true,Ne.symm j]

theorem safe_ends (q : Experiment) (a : q.Label) (e : q.Pair) (y : Word q.ky) :
    ((∀ v, q.agrees a (q.ends e v) y) ∧ q.safe a (fun i _ => i = false) (q.ends e) y) ↔
    q.both a e y ∧ ¬q.crossing a e y := by
  constructor
  · rintro ⟨d,t⟩
    exact ⟨⟨d false,d true⟩,fun ⟨i,r⟩ => t false true rfl i r⟩
  rintro ⟨⟨f,g⟩,b⟩
  constructor
  · intro v
    cases v
    · exact f
    exact g
  rintro u v rfl i
  cases v
  · exact (((q.match_label _ _ _).mp f).2.2 i).1
  exact fun t => b ⟨i,t⟩

theorem uncrossed (h : q.Good) {a : q.Label} (f : q.funded a) (s : q.Ω)
    {W : Word q.ky → ℝ} (w : Weight W) :
    |avg (fun y => W y * ∑ e ∈ q.graph a s, q.pairScore a s e y)| ≤
      q.degree a s.val*(2^(q.p.m/4) + q.extent a*q.fee) := by
  let F := fun y (z : Others false → Word q.p.e) =>
    W y * q.diff s (z ⟨true,by decide⟩)
  have v (y) : Weight (F y) := by
    intro z
    rw [show F y z = _ from rfl,abs_mul]
    exact (mul_le_mul (w _) (q.diff_le _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have c := h.comparison a s (fun i _ : Bool => i = false) false (fun _ => rfl)
    (by simp) F v (q.graph a s) q.ends (fun _ r => ends_inj r) (q.degree_nn a s.val)
    (degree_x h f s)
  refine le_trans (le_of_eq ?_) (c.trans ?_)
  · simp only [mul_sum,Avg.sum]
    congr 1
    apply sum_congr rfl
    intro e _
    apply Avg.cong
    intro y
    simp only [tap,q.safe_ends,pairScore]
    split
    · simp only [cent,F,ends,↓reduceIte,Bool.false_eq_true]
      ring
    simp
  have u := mul_le_mul_of_nonneg_right (num_edges f s) q.fee_nn
  nlinarith only [u]

end PolylogExtractors.Expanded.Experiment

end
