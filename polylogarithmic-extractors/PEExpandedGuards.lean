module

public import PEExpandedRowLabel

public section
noncomputable section

/-! # Counting labels supported by a point -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- The observation, markers and seeds remaining after the reported hashes are erased. -/
abbrev Shape (q : Experiment) := Word q.p.obs × (Fin q.p.t → Option q.Ω)

/-- Size before testing the second input. -/
@[expose] def extent (q : Experiment) (a : q.Label) : ℝ :=
  Nat.card {x // q.inA a x}

/-- Erase the reported hash values. -/
@[expose] def erase (q : Experiment) (a : q.Label) : q.Shape :=
  (a.1,fun i => (a.2 i).map Prod.fst)

theorem unshift {a : q.Label} {x : Word q.p.k} (b : q.inA a x) (i : Fin q.p.t) :
    ((q.erase a).2 i).map (fun s => q.locate s (q.f i (q.X x))) = a.2 i := by
  dsimp only [erase]
  cases e : a.2 i with
  | none => rfl
  | some z =>
    change some ⟨z.1,q.hash z.1.val (q.f i (q.X x))⟩ = some z
    rw [b i z e]

theorem identified {x : Word q.p.k} {a b : q.Label}
    (u : q.inA a x) (v : q.inA b x) (e : q.erase a = q.erase b) : a = b := by
  have obs := congrArg Prod.fst e
  refine Prod.ext obs ?_
  funext i
  exact ((unshift u i).symm.trans (by rw [e])).trans (unshift v i)

private theorem sum_extent (V : Finset q.Label) :
    ∑ a ∈ V, q.extent a = ∑ x, ((V.filter fun a => q.inA a x).card:ℝ) := by
  have e (a : q.Label) : q.extent a = ∑ x, if q.inA a x then 1 else 0 := by
    rw [extent,Nat.card_eq_fintype_card,Fintype.card_subtype,sum_boole]
  simp only [e]
  rw [sum_comm]
  simp only [sum_boole]

/-- At a fixed first index each shape has one completion, before testing agreement. -/
theorem appearances_eq (q : Experiment) :
    (∑ a, q.extent a) = 2^q.p.k * q.shapes := by
  have count (x : Word q.p.k) :
      (univ.filter fun a => q.inA a x).card = Fintype.card q.Shape := by
    rw [← card_univ]
    refine card_bij (fun a _ => q.erase a) (fun _ _ => mem_univ _)
      (fun _ h _ k => identified (mem_filter.mp h).2 (mem_filter.mp k).2) ?_
    rintro ⟨u,f⟩ _
    let a : q.Label := (u,fun i => (f i).map fun s => q.locate s (q.f i (q.X x)))
    refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext rfl ?_⟩
    · intro i z h
      dsimp only [a] at h
      obtain ⟨s,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    funext i
    dsimp only [erase,a]
    cases f i <;> rfl
  rw [sum_extent]
  simp only [count,sum_const,card_univ,nsmul_eq_mul,TV.card_real]
  rw [Fintype.card_prod,Nat.cast_mul,TV.card_real,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_option,Nat.cast_pow,Nat.cast_add,Nat.cast_one,add_comm,shapes,
    Nat.card_eq_fintype_card]

theorem appearances (q : Experiment) :
    (∑ a, q.extent a) ≤ 2^q.p.k * q.shapes :=
  q.appearances_eq.le

end PolylogExtractors.Expanded.Experiment

end

/-! ## Row and point masses before a seed comparison -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- First cutoff. -/
@[expose] def funded (q : Experiment) (a : q.Label) : Prop :=
  q.p.δ*q.base ≤ q.bar a

/-- Second cutoff. -/
@[expose] def large (q : Experiment) (r : q.Row) : Prop :=
  q.p.δ*q.bar r.2 ≤ q.N r

/-- Avoid every reported seed. -/
@[expose] def fresh (q : Experiment) (a : q.Label) (s : q.Ω) : Prop :=
  ∀ i w, a.2 i = some w → s ≠ w.1

/-- The surviving set of first indices before asking for the seed reports. -/
@[expose] def bucket (q : Experiment) (a : q.Label) (z : q.Cell) :=
  univ.filter fun x => q.inA a x ∧ q.hash z.1.val (q.X x) = z.2 ∧ q.trim a z x

theorem shape_pos (q : Experiment) : 0 < q.shapes := by unfold shapes; positivity

theorem wt_nn (q : Experiment) (a : q.Label) (x : Word q.p.k) : 0 ≤ q.wt a x :=
  Avg.nonneg fun _ => by split <;> simp

theorem wt_one (q : Experiment) (a : q.Label) (x : Word q.p.k) : q.wt a x ≤ 1 :=
  Avg.le fun _ => by split <;> simp

theorem wt_zero {a : q.Label} {x : Word q.p.k} (h : ¬q.inA a x) : q.wt a x = 0 := by
  simp [wt,h,Avg.czero]

theorem bar_sum (q : Experiment) (a : q.Label) : ∑ x, q.wt a x = q.bar a := by
  unfold wt bar
  rw [← Avg.sum]
  exact Avg.cong fun y => by simp only [fitted,counted]

theorem funded.pos {a : q.Label} (h : q.funded a) : 0 < q.bar a :=
  lt_of_lt_of_le (mul_pos (precision _) q.base_pos) h

theorem live.pos {r : q.Row} {z : q.Cell} (h : q.live r z) : 0 < q.N r :=
  lt_of_lt_of_le (mul_pos (precision _) (funded.pos h.1)) h.2.1

theorem label_weight {r : q.Row} (a : q.funded r.2) (b : q.large r) :
    q.p.δ * (q.p.δ*q.base) ≤ q.N r :=
  (mul_le_mul_of_nonneg_left a (precision _).le).trans b

end PolylogExtractors.Expanded.Experiment

end

/-! ## A degree bound for every surviving hash fiber -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Uniform upper bound on the trimmed fiber. -/
@[expose] def degree (q : Experiment) (a : q.Label) (s : q.p.Code) :=
  4*q.shapes*q.bar a/(q.p.δ*q.capacity s)

theorem degree_nn (q : Experiment) (a : q.Label) (s : q.p.Code) : 0 ≤ q.degree a s :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) q.shape_pos.le) (q.bar_nn _))
    (mul_pos (precision _) (q.capacity_pos _)).le

theorem regular {a : q.Label} {z : q.Cell} (h : q.funded a)
   :
    ((q.bucket a z).card:ℝ) * (q.p.δ/q.shapes/q.bar a) ≤ 2/q.capacity z.1.val := by
  have v (x) (j : x ∈ q.bucket a z) :
      q.p.δ / q.shapes ≤ q.wt a x ∧ (∑ u, if q.hash z.1.val (q.X u) = z.2 then
        q.wt a u / q.bar a else 0) ≤ 2 / q.capacity z.1.val := by
    exact (mem_filter.mp j).2.2.2
  rcases (q.bucket a z).eq_empty_or_nonempty with f|⟨x,j⟩
  · rw [f,card_empty,Nat.cast_zero,zero_mul]
    exact div_nonneg (by norm_num) (q.capacity_pos _).le
  apply le_trans _ (v x j).2
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun u t =>
    div_le_div_of_nonneg_right (v u t).1 h.pos.le) ?_
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun u t => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2.2.1⟩
  exact fun u _ _ => div_nonneg (q.wt_nn _ _) h.pos.le

theorem degree_bound {a : q.Label} (b : q.funded a) (z : q.Cell) :
    ((q.bucket a z).card:ℝ) ≤ q.degree a z.1.val := by
  have p := q.shape_pos
  have u := precision q.p
  have c := q.capacity_pos z.1.val
  have g := b.pos
  unfold degree
  have z' := regular (z := z) b
  field_simp at z' ⊢
  nlinarith [mul_pos p g]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Reading the changed entries of a label -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Indices of changed arguments, whose reports contain an output. -/
abbrev Active (q : Experiment) (a : q.Label) := {i // (a.2 i).isSome}

/-- Indices marked as unchanged, with no output recorded. -/
abbrev Fixed (q : Experiment) (a : q.Label) := {i // a.2 i = none}

/-- Seed recorded at a changed argument. -/
@[expose] def target (q : Experiment) (a : q.Label) (i : q.Active a) :=
  ((a.2 i.val).get i.property).1

theorem entry (q : Experiment) (a : q.Label) (i : q.Active a) :
    a.2 i.val = some ((a.2 i.val).get i.property) := (Option.some_get _).symm

theorem participation (q : Experiment) (a : q.Label) : Fintype.card (q.Active a) ≤ q.p.t :=
  (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le

theorem match_label (q : Experiment) (a : q.Label) (x : Word q.p.k) (y : Word q.ky) :
    q.agrees a x y ↔ q.A x y = a.1 ∧ (∀ i : q.Fixed a, q.rival i.val x y = q.main x y) ∧
      ∀ i : q.Active a, q.rival i.val x y ≠ q.main x y ∧
        q.seedAt (q.rival i.val x y) = q.target a i := by
  unfold agrees
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    constructor
    · intro i
      have u := h i.val
      rw [i.property] at u
      exact u
    intro i
    have u := h i.val
    rw [q.entry a i] at u
    exact ⟨u.1,Subtype.ext u.2⟩
  intro h i
  cases e : a.2 i with
  | none => exact h.1 ⟨i,e⟩
  | some z =>
    let l : q.Active a := ⟨i,by simp [e]⟩
    have u := h.2 l
    have r : z.1 = q.target a l :=
      congrArg Prod.fst (Option.some.inj (e.symm.trans (q.entry a l)))
    exact ⟨u.1,congrArg Subtype.val (u.2.trans r.symm)⟩

theorem split_eq (q : Experiment) (i : Fin q.p.t) (x z : Word q.p.k) (y : Word q.ky) :
    q.f i (q.X x) - q.X z = q.Y y - q.g i (q.Y y) ↔ q.rival i x y = q.main z y := by
  unfold rival main
  rw [sub_eq_sub_iff_add_eq_add,add_comm (q.Y y)]

/-- The centered seed equation as a function of the raw word. -/
@[expose] def diff (q : Experiment) (s : q.Ω) (w : Word q.p.e) : ℝ :=
  (if q.pull w = s then 1 else 0) - q.prob s.val

theorem prob_le (q : Experiment) (s : q.Ω) : q.prob s.val ≤ 1 :=
  (single_le_sum (f := fun i : q.Ω => q.prob i.val)
    (fun _ _ => q.prob_nn _) (mem_univ s)).trans_eq q.sum_prob

theorem diff_le (q : Experiment) (s : q.Ω) : Weight (q.diff s) := by
  intro w
  have a := q.prob_le s
  have b := q.prob_nn s.val
  rw [diff,abs_le]
  split <;> constructor <;> linarith

theorem avg_hit (q : Experiment) (s : q.Ω) :
    avg (fun w => if q.pull w = s then 1 else 0) = q.prob s.val := by
  rw [q.by_seed (fun z => if z = s then 1 else 0)]
  simp

end PolylogExtractors.Expanded.Experiment

end

/-! ## Additional equality and inequality tests in the tuple experiment -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

variable {ι : Type} [Fintype ι]

/-- Indices other than the selected index. -/
abbrev Others (u : ι) := {i // i ≠ u}

/-- Other honest seeds followed by all reported seeds. -/
abbrev Raw (q : Experiment) (a : q.Label) (u : ι) :=
  Others u ⊕ (ι × q.Active a)

/-- Extra inequalities. We charge the self tests too, including the
    redundant tests at the distinguished coordinate. -/
@[expose] def guards (q : Experiment) (a : q.Label) (P : ι → ι → Prop) :=
  univ.filter (fun z : ι × ι × q.Active a => z.1 = z.2.1 ∨ P z.1 z.2.1)

theorem raw_size (q : Experiment) (a : q.Label) (u : ι) (l : Fintype.card ι ≤ 2) :
    Fintype.card (q.Raw a u) ≤ q.p.need.R := by
  unfold Raw
  rw [Fintype.card_sum,Fintype.card_prod]
  have c : Fintype.card (Others u) ≤ 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = u),Fintype.card_subtype_eq]
    omega
  have t := Nat.mul_le_mul l (q.participation a)
  change _ ≤ 2*q.p.t+1
  omega

theorem guard_size (q : Experiment) (a : q.Label) (P : ι → ι → Prop)
    (l : Fintype.card ι ≤ 2) :
    (q.guards a P).card ≤ 4*q.p.t := by
  apply (card_le_univ _).trans
  rw [Fintype.card_prod,Fintype.card_prod,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul l l) (q.participation a)

/-- The inequalities exclude all crossings requested by P. -/
@[expose] def safe (q : Experiment) (a : q.Label) (P : ι → ι → Prop)
    (x : ι → Word q.p.k) (y : Word q.ky) : Prop :=
  ∀ u v, P u v → ∀ i : q.Active a, q.rival i.val (x v) y ≠ q.main (x u) y

/-- Left contribution to a retained main or changed argument. -/
@[expose] def recordL (q : Experiment) (a : q.Label) (u : ι)
    (x : ι → Word q.p.k) (i : q.Raw a u) : Word q.p.n :=
  Sum.elim (fun j => q.X (x j.val)) (fun z => q.f z.2.val (q.X (x z.1))) i

/-- Right contribution to a retained main or changed argument. -/
@[expose] def recordR (q : Experiment) (a : q.Label) (u : ι)
    (y : Word q.ky) (i : q.Raw a u) : Word q.p.n :=
  Sum.elim (fun _ => q.Y y) (fun z => q.g z.2.val (q.Y y)) i

/-- Displacement of a left argument under the specified change. -/
@[expose] def markL (q : Experiment) (a : q.Label) (x : ι → Word q.p.k)
    (j : ι × q.Fixed a) := q.f j.2.val (q.X (x j.1)) - q.X (x j.1)

/-- Negative displacement of a right argument under the specified change. -/
@[expose] def markR (q : Experiment) (a : q.Label) (y : Word q.ky)
    (j : ι × q.Fixed a) := q.Y y - q.g j.2.val (q.Y y)

/-- Left difference between a changed argument and a specified main argument. -/
@[expose] def guardL (q : Experiment) (a : q.Label) (x : ι → Word q.p.k)
    (j : ι × ι × q.Active a) := q.f j.2.2.val (q.X (x j.2.1)) - q.X (x j.1)

/-- Right difference tested against the corresponding left difference. -/
@[expose] def guardR (q : Experiment) (a : q.Label) (y : Word q.ky)
    (j : ι × ι × q.Active a) := q.Y y - q.g j.2.2.val (q.Y y)

/-- All seed words at active indices decode to the seeds recorded in the label. -/
@[expose] def acceptable (q : Experiment) (a : q.Label) (u : ι)
    (w : q.Raw a u → Word q.p.e) :=
  ∀ v (i : q.Active a), q.pull (w (.inr (v,i))) = q.target a i

theorem screens (h : q.Basic) (a : q.Label) (P : ι → ι → Prop) (u : ι)
    (z : ∀ v, P u v) (x : ι → Word q.p.k) (ix : Function.Injective x) (y : Word q.ky) :
    ((∀ v, q.agrees a (x v) y) ∧ q.safe a P x y) ↔
      ((∀ v, q.A (x v) y = a.1) ∧ q.markL a x = q.markR (ι := ι) a y ∧
        (∀ j ∈ q.guards a P, q.guardL a x j ≠ q.guardR a y j) ∧
        ∀ i, q.recordL a u x i + q.recordR a u y i ≠ q.X (x u) + q.Y y) ∧
      q.acceptable a u (fun i => q.G (q.recordL a u x i + q.recordR a u y i)) := by
  simp only [match_label]
  constructor
  · rintro ⟨m,b⟩
    refine ⟨⟨fun v => (m v).1,funext fun j => (q.split_eq _ _ _ _).mpr ((m _).2.1 _),?_,?_⟩,
      fun v i => ((m v).2.2 i).2⟩
    · rintro ⟨w,v,i⟩ k
      rw [guardL,guardR,ne_eq,q.split_eq]
      rcases (mem_filter.mp k).2 with g|g
      · change w = v at g
        subst w
        exact ((m v).2.2 i).1
      exact b w v g i
    rintro (i|⟨v,i⟩)
    · exact fun e => i.property (ix (h.injX (add_right_cancel e)))
    exact b _ _ (z v) i
  rintro ⟨⟨o,r,g,_⟩,v⟩
  have d (w l : ι) (e : w = l ∨ P w l) (i : q.Active a) :
      q.rival i.val (x l) y ≠ q.main (x w) y :=
    fun b => g (w,l,i) (mem_filter.mpr ⟨mem_univ _,e⟩) ((q.split_eq _ _ _ _).mpr b)
  exact ⟨fun l => ⟨o l,fun i => (q.split_eq _ _ _ _).mp (congrFun r (l,i)),
    fun i => ⟨d _ _ (Or.inl rfl) i,v _ _⟩⟩,fun w l e => d w l (Or.inr e)⟩

end PolylogExtractors.Expanded.Experiment

end
