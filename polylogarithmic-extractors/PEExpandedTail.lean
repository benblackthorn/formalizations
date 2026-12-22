module

public import PEExpandedBudget

public section
noncomputable section

/-! # Numerical requirements for a rational sum scheme -/

section

namespace PolylogExtractors.Expanded
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Scheme)

/-- Number of evaluation points reserved against poles from `t` changes and the original
argument. -/
abbrev count (D t : ℕ) := 2*(t+1)*Poles.limit D + 1

/-- Use the common plan for joint changes with parameter `C`. -/
abbrev spec (v : ListCase) (C : ℕ) : Plan := JointChanges.basis v C

/-- Conditions fitting the reader, rational seed tests and partition costs within the available
entropy. -/
structure Layout (γ : ℝ) (R G D H : ℕ) (p : Plan) : Prop where
  setup : p.Setup
  rank : p.ρ ≤ p.n
  reader : H*(p.u+3)*readRatio (p.u+3) (p.m-3*p.u) ≤ p.d
  seed : Budget p R G D (count D p.t) (target p.n G)
  parts : ∀ k : ℕ, (1/2+γ)*p.n ≤ k → width γ p.n + (target p.n G + (p.a₀+1)) ≤ k
  short : p.m/4 ≤ target p.n G
  space : p.m + target p.n G ≤ p.n

namespace Layout

variable {γ : ℝ} {R G D H : ℕ} {p : Plan} (b : Layout γ R G D H p) (h : LongRead H)
open JointChanges.Plan Disclosure

theorem dim (b : Layout γ R G D H p) : 1 ≤ p.n ∧ p.k ≤ p.n :=
  let lo := (ambient_bounds p.mode p.v.n).1
  ⟨b.setup.dim.trans lo, b.setup.cap.trans lo⟩

/-- Request a linear reader at entropy `m − 3u` with error exponent `u + 3`. -/
@[expose] def long : LongRequest :=
  ⟨⟨p.n,p.m-3*p.u,p.u+3,b.dim.1,by have := b.dim; have := b.setup.valid_m; omega,by omega⟩,
    by change scale p.n ≤ p.u+3; unfold Plan.u Plan.B; omega,
    by
      have := b.setup.ordered
      have := b.setup.width
      change 8*(p.u+3) ≤ p.m-3*p.u
      have := b.setup.sizes
      omega⟩

/-- Trim the padded reader to the bits remaining after the seed, before repair. -/
@[expose] def initial (a : Bool) (s : Word p.d) (x : Word p.n) : Word (p.m+a.toNat-p.d) :=
  window _ 0 (h.padded b.long p.d s x)

theorem initial_ok (a : Bool) :
    Strong (b.initial h a) (p.m-3*p.u) (p.u+3) := by
  have j := h.padded_law (i:=b.long) (d:=p.d) b.reader
  refine ⟨fun s x y => ?_,Readout.prefix_sound j.2 ?_⟩
  · exact (congrArg (window (p.m+a.toNat-p.d) 0) (j.1 s x y)).trans (Window.add _ _ _ _)
  change p.m+a.toNat-p.d ≤ p.m-3*p.u-8*(p.u+3)
  have := b.setup.width
  have := Bool.toNat_le a
  have := p.basic
  unfold Plan.u at *
  omega

/-- Combine the rational seed map with a reader repaired for surjectivity. -/
@[expose] def make (a : Bool) : Scheme p a :=
  ⟨Dense.Seed.many R p.e D (count D p.t),
    Repair.replace id id (fallback .sum p.n (p.m+a.toNat-p.d)) (b.initial h a)⟩

theorem strong (a : Bool) : Strong (b.make h a).H (p.m-3*p.u) p.u :=
  Repair.changed_strength (b.initial_ok h a) Function.injective_id Function.injective_id
    (fun _ _ => rfl) (fun _ _ => rfl) (fallback_add .sum _ _)
    (by have := b.dim; have := b.setup.valid_m; omega)

theorem onto (a : Bool) (s : Word p.d) : Function.Surjective ((b.make h a).H s) := by
  have l : p.m+a.toNat-p.d ≤ p.n := by
    have := b.setup.valid_m
    have := b.dim
    have := b.setup.sizes
    have := Bool.toNat_le a
    omega
  exact (Repair.fills_replace (fallback_full .sum l) (b.initial h a) s).1

end Layout

end PolylogExtractors.Expanded

end

/-! ## The rank test and correction for one linear suffix -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Port)
variable {γ : ℝ} {R G D H : ℕ} {I : Type} {N : I → ℕ} {v : I → ℕ → ℕ}
  {p : I → Plan} (h : LongRead H) (e : Port N v p) (b : ∀ i, Layout γ R G D H (p i))
  (a : Bool) {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).n}

include e

theorem first_read (u : Program N v (fun i => number (s i)))
    (j : Program N v (fun i => number (x i))) :
    Program N v (fun i => number ((b i).initial h a (s i) (x i))) := by
  have d := h.call (i := fun i => (b i).long) e.ambient
    (e.width.sub ((Small.const 3).mul e.precision)) (e.precision.add (.const 3))
    (z := s) (u := x) u j
  exact d.extract (e.tail a) (.const 0)

theorem corrected (u : Program N v (fun i => number (s i)))
    (j : Program N v (fun i => number (x i))) :
    Program N v (fun i => number (((b i).make h a).H (s i) (x i))) := by
  let n := fun i => (p i).n
  let A := fun i => (b i).initial h a (s i)
  have r := Program.oneHot (e.ambient.ix n) (a:=fun i => i.2) e.ambient.index
  have l := Echelon.program_rank (L:=A) e.ambient (e.tail a) (fun i => (b i).dim.1)
    (fun i => ((b i).initial_ok h a).1 (s i))
    (first_read h (e.ix n) (fun i => b i.1) a (s:=fun i => s i.1)
      (x:=fun i => Pi.single i.2 1) (u.ix n) r)
  refine (l.branch (j.extract (e.tail a) (.const 0)) (first_read h e b a u j)).agree fun i => ?_
  change (if Program.truth (Function.Surjective (A i)) = 0 then _ else _) =
    number ((if Repair.fills id id (A i) then A i
      else window ((p i).m+a.toNat-(p i).d) 0) (x i))
  by_cases t : Function.Surjective (A i) <;> simp [Program.truth,Repair.fills,t]
  rfl

end PolylogExtractors.Expanded.Layout

end

/-! # Paying for the words and the observation levels just once -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense Dense.Binary
open JointChanges (Plan)

variable {p : Plan} {R G D m k t l : ℕ} {I J X Y : Type}
  [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype J]
  {μ : X → ℝ} {η : Y → ℝ} {P : J → X → Y → Prop}
  {a : X → Word p.n} {b : Y → Word p.n}
  {f : I → X → Word p.n} {g : I → Word p.n → Word p.n}
  {S : Set (Word p.n)} {T : Set Y}

theorem Budget.bias (h : Budget p R G D m k)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hg : ∀ i, Dense.Seed.RationalOn (menu p.n R) D S (g i))
    (ht : ∀ y ∈ T, b y ∈ S) (hy : ∀ y, η y ≠ 0 → y ∈ T)
    (hμ : Source μ (p.m/4)) (hη : Source η k)
    (hi : Fintype.card I ≤ p.need.R) (hj : Fintype.card J ≤ 2)
    (hp : ∀ j, Level (P j) T p.ρ) :
    let H := Dense.Seed.many R p.e D m
    Spectrum.Bias (fun x y => if ∀ j, P j x y then
      if ∀ i, f i x + g i (b y) ≠ a x+b y then μ x*η y else 0 else 0)
      (fun x y => Dense.Seed.pack (H (a x+b y)) (fun i => H (f i x+g i (b y))))
      none (1/2^((Fintype.card I+1)*p.e+p.a₀)) := by
  have raw := Dense.Seed.many_bias (F:=f) (a:=a) (b:=b) (g:=g) (D:=D) (R:=R)
    (h:=p.m/4) (k:=k) (S:=S) (d:=p.e) (m:=m) (A:=tested p+1) (G:=G)
    ha hb hg (fun y e => ht y (hy y e)) hμ hη
    h.power h.width h.room ((Nat.mul_le_mul_right _ hi).trans_lt h.points)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi 1)))).trans h.degree)
  have v := (raw.mono (h.loss hi)).factors (by positivity) hp (by
    intro x y e
    have hz := not_not.mp (mt (hy y) e)
    simp [hz])
  apply v.mono
  apply History.Schedule.scaled_fee
  have j := Nat.mul_le_mul_right p.ρ hj
  have i := Nat.mul_le_mul_right p.e (Nat.add_le_add_right hi 1)
  unfold tested
  omega

end PolylogExtractors.Expanded

end

/-! ## Averaging signed comparisons over the original dense support -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense

variable {k l t a : ℕ} {d : ℝ}

/-- Tests bounded by two include a difference of two signed tests. -/
theorem blend (c : Word l → Word t) (F : Word l → ℝ)
    (hc : t+(k+(a+1)) ≤ l) (hw : ∀ y, |F y| ≤ 2) (hd : 1 ≤ d)
    (H : ∀ i η, Source η k → (∀ y, η y ≠ 0 → c y = i) →
      |∑ y, η y * F y| ≤ d*(1/2^a)) :
    |avg F| ≤ d*(2*(1/(2:ℝ)^a)) := by
  have h : Fintype.card (Word t) * 2^(k+(a+1)) ≤ 2^l := by
    simpa [Word,ZMod.card,pow_add] using (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  have e := by_part c (fun y => F y/2) h (fun y => by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hw y]) (show 0 ≤ d*(1/2^a)/2 by
      have : 0 ≤ d := by linarith
      positivity)
    (fun i η he hv => by
      simp only [← mul_div_assoc,← sum_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [mul_div_assoc d]
      exact div_le_div_of_nonneg_right (H i η he hv) (by norm_num))
  rw [Avg.div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ] at e
  have b := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1/(2:ℝ)^a by positivity)
  rw [div_mul_eq_div_div] at e
  linarith only [e,b]

end PolylogExtractors.Expanded

end

/-! ## Dense tests on each class of the second input -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

/-- Entropy and observation bounds on partition parts where each right substitution is rational. -/
structure Access (q : Experiment) (R G D m k : ℕ) {t : ℕ}
    (c : Word q.ky → Word t) : Prop extends Basic q where
  size : Budget q.p R G D m k
  ample : t+(k+(q.p.a₀+1)) ≤ q.ky
  levels : OnParts c q.A q.p.ρ
  maps : ∀ i j, Dense.Seed.RationalOn (menu q.p.n R) D (q.Y '' {y | c y = i}) (q.g j)
  seed : q.G = Dense.Seed.many R q.p.e D m

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {I J X : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]

theorem Access.bias (h : Access q R G D m k c)
    {u : X → Word q.p.n} (hu : Function.Injective u)
    {μ : X → ℝ} {η : Word q.ky → ℝ} {i : Word t}
    (hx : Source μ (q.p.m/4)) (hy : Source η k) (hi : ∀ y, η y ≠ 0 → c y = i)
    {P : J → X → Word q.ky → Prop} (hp : ∀ j, Level (P j) {y | c y = i} q.p.ρ)
    (f : I → X → Word q.p.n) (g : I → Word q.p.n → Word q.p.n)
    (hg : ∀ j, g j = id ∨ ∃ l, g j = q.g l)
    (e : Fintype.card I ≤ q.p.need.R) (z : Fintype.card J ≤ 2) :
    Spectrum.Bias (fun x y => if ∀ j, P j x y then
      if ∀ j, f j x + g j (q.Y y) ≠ u x + q.Y y then μ x*η y else 0 else 0)
      (fun x y => Dense.Seed.pack (q.G (u x + q.Y y))
        (fun j => q.G (f j x + g j (q.Y y))))
      none (1/2^((Fintype.card I+1)*q.p.e+q.p.a₀)) := by
  rw [h.seed]
  refine h.size.bias (P:=P) (f:=f) (g:=g) (S:=q.Y '' {y | c y = i})
    hu h.injY ?_ (fun y hy => ⟨y,hy,rfl⟩) hi hx hy e z hp
  intro j
  rcases hg j with a|⟨l,a⟩
  · rw [a]
    exact Expanded.identity _ _ h.size.room.positive
  rw [a]
  exact h.maps i l

end PolylogExtractors.Expanded.Experiment

end

/-! ## Only the original right substitutions occur in every graph test -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {ι A : Type} [Fintype ι] [Nonempty A] (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
  (u : ι) (z : ∀ j, P u j) (l : Fintype.card ι ≤ 2)
  (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))

/-- Use the identity for unchanged right inputs and the indexed substitution for rivals. -/
@[expose] def rivalFn (j : q.Raw a u) : Word q.p.n → Word q.p.n :=
  Sum.elim (fun _ => id) (fun j => q.g j.2.val) j

omit [Fintype ι] in
theorem rivals (j : q.Raw a u) :
    rivalFn a u j = id ∨ ∃ l, rivalFn a u j = q.g l := by
  rcases j with j|j
  · exact .inl rfl
  exact .inr ⟨_,rfl⟩

omit [Fintype ι] in
theorem rival_value (y : Word q.ky) (j : q.Raw a u) :
    q.recordR a u y j = rivalFn a u j (q.Y y) := by cases j <;> rfl

theorem rearrange (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    (x y z : ℝ) :
    x * y * (if p ∧ q ∧ r ∧ s then z else 0) =
    if r then if q then (if p then (if s then x*y else 0) else 0)*z else 0 else 0 := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> simp [a,b,c,ite_mul]

include z in
theorem weights (h : q.Basic) (x : ι → Word q.p.k) (ix : Function.Injective x)
    (y : Word q.ky) (μ η : ℝ) :
    μ * η * q.tap a s P u F x y =
      if ∀ j ∈ q.guards a P, q.guardL a x j ≠ q.guardR a y j then
        if q.markL a x = q.markR (ι := ι) a y then
          (if ∀ j, q.A (x j) y = a.1 then
            if ∀ j, q.recordL a u x j + rivalFn a u j (q.Y y) ≠ q.X (x u)+q.Y y
            then μ*η else 0 else 0) *
          let T := q.testAnswer a s u F y
            (fun j => q.G (q.recordL a u x j + rivalFn a u j (q.Y y)))
          T (q.G (q.X (x u)+q.Y y)) - avg T
        else 0 else 0 := by
  rw [transfer h a s P u z F x ix y]
  simp only [rival_value]
  rw [rearrange]

end PolylogExtractors.Expanded.Experiment

end

/-! # Signed comparison on a graph with a designated representative -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {ι A : Type} [Fintype ι] [Nonempty A] (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
  (u : ι) (z : ∀ j, P u j) (l : Fintype.card ι ≤ 2)
  (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))

include z l v in
theorem Access.edge (h : Access q R G D m k c)
    (x : Word q.p.n → ι → Word q.p.k) (μ : Word q.p.n → ℝ) (hx : Source μ (q.p.m/4))
    (xv : ∀ w, μ w ≠ 0 → Function.Injective (x w) ∧ q.X (x w u) = w)
    (i : Word t) (η : Word q.ky → ℝ) (hy : Source η k) (hi : ∀ y, η y ≠ 0 → c y = i) :
    |∑ w, ∑ y, μ w * η y * q.tap a s P u F (x w) y| ≤
      2^(q.guards a P).card*(1/(2:ℝ)^q.p.a₀) := by
  let f (j : q.Raw a u) (w : Word q.p.n) := q.recordL a u (x w) j
  let B (j : ι) (w : Word q.p.n) (y : Word q.ky) := q.A (x w j) y = a.1
  have levels (j : ι) : Level (B j) {y | c y = i} q.p.ρ :=
    (h.levels i a.1).pull (fun w => x w j) id (fun _ g => g)
  have e := h.bias (u:=id) Function.injective_id hx hy hi levels f (rivalFn a u)
    (rivals a u) (q.raw_size a u l) l
  have d := Dense.Seed.compare e (by positivity) (q.answer_le a s u F v)
  have r := (d.eq (fun w => q.markL a (x w)) (q.markR a)).avoid (q.guards a P)
    (fun j w => q.guardL a (x w) j) (fun j y => q.guardR a y j)
  refine le_trans (le_of_eq ?_)
    (r.plain.trans (mul_le_mul_of_nonneg_left
      (History.Schedule.scaled_fee (le_refl _)) (by positivity)))
  congr 1
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  by_cases mw : μ w = 0
  · simp [mw]
  obtain ⟨j,hj⟩ := xv w mw
  rw [weights a s P u z F h.toBasic (x w) j y,hj]
  congr 7

end PolylogExtractors.Expanded.Experiment

end

/-! ## Reconstructing a signed test with the first input retained -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  (U : q.Mask) (i : Word q.p.obs) (T : Word q.p.k → q.Label → q.Ω → ℝ)
  (b : ∀ x a, Weight (T x a))

/-- Restrict the test contrast to observation `i` and exact change set `U`. -/
@[expose] def marked (x : Word q.p.k) (y : Word q.ky) :=
  if q.A x y = i then if q.changedAt x y = U then q.contrast T x y else 0 else 0

/-- Evaluate the test after reconstructing the label and parsing the original seed. -/
@[expose] def maskedTest (x : Word q.p.k) (z : ↥U → Word q.p.e) (w : Word q.p.e) :=
  T x (q.recover U i (q.X x) z) (q.pull w)

theorem view_value (x : Word q.p.k) (y : Word q.ky) (u v : ℝ) :
    u*v*marked U i T x y =
    if q.rightMark U (q.X x) = q.leftMark U (q.Y y) then
      (if ∀ _ : Unit, q.A x y = i then
        if ∀ j : ↥U, q.rival j.val x y ≠ q.main x y then v*u else 0 else 0) *
      let test := maskedTest U i T x (fun j => q.G (q.rival j.val x y))
      test (q.G (q.main x y)) - avg test
    else 0 := by
  by_cases h : q.A x y = i
  · subst i
    rw [ite_eq_left (show ∀ _ : Unit, q.A x y = q.A x y from fun _ => rfl)]
    by_cases g : q.changedAt x y = U
    · obtain ⟨a,d⟩ := (q.match_mark U x y).mp g
      unfold maskedTest
      simp only [marked,g,ite_true,q.recover_eq g,contrast,seedAt,a.symm,
        ite_eq_left d,mul_comm u v]
    simp only [marked,ite_true,ite_eq_right g,mul_zero]
    split
    · next e =>
      have w := mt (q.match_mark U x y).mpr g
      have f := fun j => w ⟨e.symm,j⟩
      rw [ite_eq_right f,zero_mul]
    rfl
  simp [marked,h]

include b in
theorem mark_bound (x : Word q.p.k) (y : Word q.ky) : |marked U i T x y| ≤ 2 := by
  unfold marked
  split_ifs
  · refine (abs_sub _ _).trans ?_
    have e := (Avg.abs_le _).trans (Avg.le fun z => b x (q.label x y) (q.pull z))
    exact (add_le_add (b x _ _) e).trans (by norm_num)
  all_goals norm_num

end PolylogExtractors.Expanded.Experiment

end

/-! ## The first signed comparison on a dense support -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  (U : q.Mask) (i : Word q.p.obs) (T : Word q.p.k → q.Label → q.Ω → ℝ)
  (b : ∀ x a, Weight (T x a))

include b in
theorem Access.mask (h : Access q R G D m k c) :
    |avg (fun y => avg fun x => marked U i T x y)| ≤ 2*(1/2^q.p.a₀) := by
  rw [← one_mul (2*(1/(2:ℝ)^q.p.a₀))]
  refine blend c _ h.ample (fun y => (Avg.abs_le _).trans (Avg.le fun x =>
    mark_bound _ _ _ b _ _)) le_rfl ?_
  intro a η hy he
  have j : Fintype.card ↥U ≤ q.p.need.R := by
    have r := Fintype.card_subtype_le (fun i => i ∈ U)
    rw [Fintype.card_fin] at r
    exact r.trans (show q.p.t ≤ 2*q.p.t+1 by omega)
  have bound : q.p.m / 4 ≤ q.p.k := by have := h.scale.valid_m; omega
  have H := h.bias (P:=fun _ : Unit => fun x y => q.A x y = i)
    h.injX (Dense.full bound) hy he (fun _ => h.levels a i)
    (fun j : ↥U => fun x => q.f j.val (q.X x)) (fun j => q.g j.val)
    (fun j => Or.inr ⟨j.val,rfl⟩) j (by simp)
  have K := Dense.Seed.left H (by positivity) (T:=maskedTest U i T) (fun _ _ _ => b _ _ _)
  have L := (K.eq (q.rightMark U ∘ q.X) (q.leftMark U ∘ q.Y)).plain
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (L.trans (History.Schedule.scaled_fee (le_refl _)))
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← flat_avg,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc]
  rw [view_value U i T x y]
  simp only [Function.comp_apply,main,rival]
  congr 6

end PolylogExtractors.Expanded.Experiment

end

/-! ## The two comparison hypotheses furnished by the reciprocal sum -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {ι A : Type} [Fintype ι] [Nonempty A] (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
  (u : ι) (z : ∀ j, P u j) (l : Fintype.card ι ≤ 2)
  (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))

include z l v in
theorem Access.graph (h : Access q R G D m k c)
    (S : Finset A) (x : A → ι → Word q.p.k) (ix : ∀ r ∈ S, Function.Injective (x r))
    {B : ℝ} (b0 : 0 ≤ B)
    (b : ∀ r, ((S.filter (fun w => q.X (x w u) = r)).card:ℝ) ≤ B) :
    |∑ w ∈ S, avg (q.tap a s P u F (x w))| ≤ 2^(q.p.m/4)*B + S.card*q.fee := by
  refine Tables.bound (k:=q.p.m/4) S (fun w => q.X (x w u)) b0 q.fee_nn
    (fun w => avg (q.tap a s P u F (x w))) b
    (fun w _ => (Avg.abs_le _).trans (Avg.le (q.tap_le _ _ _ _ _ v _))) ?_
  intro μ hx σ hs
  let g (w : Word q.p.n) := q.tap a s P u F (x (σ w))
  have xv (w) (e : μ w ≠ 0) := And.intro (ix _ (hs w e).1) (hs w e).2
  let H (y) := ∑ w, μ w * g w y
  have w (y) : |H y| ≤ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g:=μ) ?_) ?_)
    · intro r _
      rw [abs_mul,abs_of_nonneg (hx.1 r)]
      exact mul_le_of_le_one_right (hx.1 r) (q.tap_le _ _ _ _ _ v _ _)
    rw [hx.2.1]
    norm_num
  have e : (∑ r, μ r * avg (q.tap a s P u F (x (σ r)))) = avg H := by
    unfold H g
    rw [Avg.sum]
    simp only [Avg.cmul]
  rw [e,fee]
  refine blend c _ h.ample w (one_le_pow₀ (by norm_num)) ?_
  intro i η hy hi
  have r := h.edge a s P u z l F v (fun w => x (σ w)) μ hx xv i η hy hi
  refine le_trans (le_of_eq ?_)
    (r.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (q.guard_size a P l)) (by positivity)))
  congr 1
  conv_rhs => rw [sum_comm]
  simp only [H,g,mul_sum,mul_assoc,mul_left_comm (η _) (μ _)]

theorem Access.good (h : Access q R G D m k c) : q.Good :=
  ⟨h.toBasic,fun U i T b => h.mask U i T b,
    fun a s P u z l F v S x ix => h.graph a s P u z l F v S x ix⟩

end PolylogExtractors.Expanded.Experiment

end

/-! # The rational-change comparison on arbitrary independent sources -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

variable {γ : ℝ} {R G D H C : ℕ} {v : ListCase} {a : Bool}
    (b : Layout γ R G D H (spec v C)) (h : LongRead H)

/-- Read the first argument as the sum, with an optional extra output bit. -/
@[expose] def output (a : Bool) (w : Word v.n × Word v.n) : Word (v.m+a.toNat) :=
  (b.make h a).eval w.1

theorem population {n k : ℕ} {μ : Word n → ℝ} (r : Source μ k) : 2^k ≤ Fintype.card (Word n) := by
  have s := sum_le_sum (s:=univ) (f:=μ) (g:=fun _ => (1:ℝ)/2^k) (fun x _ => r.2.2 x)
  rw [r.2.1,sum_const,card_univ,nsmul_eq_mul,mul_one_div,le_div_iff₀ (by positivity),one_mul] at s
  exact_mod_cast s

/-- The coordinates and program are fixed before the input laws and partition.
The second input is disclosed along with the joint observation and reports. -/
theorem secure (bit : JointChanges.LastBit) (more : a = true → v.second) :
    Coordinates.robust γ (fun n => Dense.Binary.menu n R) D v (b.output h a) := by
  intro l hl μ ν hp hq c A ho f g hg
  let F := b.output h a
  let Q := reports .sum f g F
  let out := fun x y => F (read .sum x y)
  obtain ⟨T,d,t⟩ := TV.optimal μ ν (fun _ _ => 1) (fun x y => (y,A x y,Q x y)) out
  let W (x y) := T (y,A x y,Q x y) (out x y) - avg (T (y,A x y,Q x y))
  obtain ⟨X,Y,i,j,e⟩ := Supports.select2 μ ν hp hq (population hp) (population hq) W
  rw [← t,TV.score]
  simp only [mul_one]
  apply e.trans
  let q := trial (b.make h a) X Y (fun x y => A (X x) (Y y)) f g
  have r : q.Access R G D (count D v.t) (target v.n G) (c ∘ Y) := by
    refine ⟨⟨b.setup,more,i,j,b.strong h a⟩,b.seed,b.parts l hl,?_,?_,rfl⟩
    · exact fun w z => (ho w z).pull X Y (fun _ a => a)
    intro w z
    obtain ⟨K,bK,mK⟩ := hg w z
    refine ⟨K,bK,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact mK _ hy
  refine Expanded.flat bit r.good (fun x y => Q (X x) (Y y)) ?_
    (fun y z a => T (Y y,z,a)) (fun _ _ _ _ => d _ _)
  intro x y u
  simp only [reports,read,cond,Prod.mk.injEq,and_true,Q,F,output]
  congr 1

end PolylogExtractors.Expanded.Layout

end

/-! ## Evaluation of the corrected sum construction -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Port)
variable {γ : ℝ} {R G D H : ℕ} {I : Type} {N : I → ℕ} {v : I → ℕ → ℕ}
  {p : I → Plan} (h : LongRead H) (e : Port N v p) (b : ∀ i, Layout γ R G D H (p i))
  (a : Bool) {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).n}

include e

theorem compute (j : Program N v (fun i => number (x i))) :
    Program N v (fun i => number (((b i).make h a).eval (x i))) := by
  let u := fun i => ((b i).make h a).G (x i)
  let s := fun i => (p i).parse a (u i)
  have d := e.names.add e.names
  have r : Small N v (fun i => count D (p i).t) :=
    (((Small.const 2).mul (e.changes.add (.const 1))).mul (.const (Poles.limit D))).add (.const 1)
  have k : Program N v (fun i => number (u i)) := Dense.Seed.many_program R D e.ambient d r (w:=x) j
  have t := e.parse (fun i => (b i).setup) a (z:=u) k
  have y := corrected h e b a (s:=s) (x:=x) t j
  refine (t.add (e.names.shift.mul y)).agree fun i => ?_
  have w : (p i).d ≤ (p i).m+a.toNat := by have := (b i).setup.sizes;omega
  exact (Plan.packed w (s i) (((b i).make h a).H (s i) (x i))).symm

end PolylogExtractors.Expanded.Layout

end

/-! ## The six numerical parameters and the sum register -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Port)
variable {γ : ℝ} {R G D H C : ℕ} {I : Type} {z : I → ListCase}

theorem bounds {p : Plan} (b : Layout γ R G D H p) :
    p.k ≤ p.v.n ∧ p.b ≤ p.n ∧ p.t ≤ p.n ∧ p.obs ≤ p.n ∧ p.ρ ≤ p.n := by
  have := b.dim
  have := b.setup.cap
  have := b.setup.valid_m
  have := b.setup.obs_le
  have := b.setup.obs_bound
  have := b.setup.many
  have := b.rank
  omega

theorem parameters (b : ∀ i, Layout γ R G D H (spec (z i) C)) :
    Port (Port.size z) (Port.inputs z) (fun x => spec (z x.1) C) := by
  let u := Bounded.self (Port.size z)
  have n : Small (Port.size z) (Port.inputs z) (Port.size z) := .reg 0 (fun _ => rfl) u
  exact ⟨n,n,.reg 1 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.1),
    .reg 2 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.1),
    .reg 3 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.2.1),
    .reg 4 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.2.2.1),
    .reg 5 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.2.2.2),.const C⟩

theorem program (b : ∀ i, Layout γ R G D H (spec (z i) C)) (h : LongRead H) (a : Bool) :
    Program (Port.size z) (Port.inputs z) (fun x => number ((b x.1).output h a x.2)) := by
  let u := Bounded.self (Port.size z)
  have j : Program (Port.size z) (Port.inputs z) (fun x => number x.2.1) :=
    Program.reg 6 (fun _ => rfl) (u.word fun x => x.2.1)
  exact compute h (parameters b) (fun x => b x.1) a (x:=fun x => x.2.1) j

end PolylogExtractors.Expanded.Layout

end

/-! ## The logarithmic factor covers the name length -/

section

namespace PolylogExtractors.Expanded.Cost
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

/-- Twice the pole bound plus one, before scaling by the list size. -/
abbrev poles (D : ℕ) := 2*Poles.limit D+1
/-- Fixed coefficient of the quadratic list-size cost for the rational tests. -/
abbrev fixed (R D G n₀ : ℕ) :=
  2^R * Poles.cost D * poles D ^ 2 + D + poles D + 4*G + n₀ + 1

/-- Coefficient `2²⁰ G C` used in the entropy reserve for the seed length. -/
abbrev bank (G C : ℕ) := 2^20*G*C
/-- Total entropy coefficient covering the reader reserve, rational tests and fixed costs. -/
abbrev price (R D G C n₀ : ℕ) :=
  16*reserve (bank G C) + 2^22*G + fixed R D G n₀ + 8

theorem spend (hc : 1 ≤ C) (hg : 1 ≤ G)
    (h : valid (price R D G C n₀) v) :
    let q := spec v C
    q.t+1 ≤ q.k ∧ fixed R D G n₀*(q.t+1)^2 ≤ q.k ∧
    2^20*G*((q.t+1)*q.d) ≤ q.m ∧ 2^20*G*q.ρ ≤ q.m := by
  let q := spec v C
  let N := q.t+1
  let L := depth N
  let T := price R D G C n₀
  let Z := bank G C
  have hn : 1 ≤ N := Nat.succ_pos _
  have hl : 1 ≤ L := JointChanges.Account.pos hn
  have hb : 1 ≤ q.B := by have := q.basic; omega
  have hz : 1 ≤ Z := Nat.mul_pos (Nat.mul_pos (by decide) hg) hc
  have hh : T*(N^2*L*q.B + N*q.ρ) ≤ q.k := h.2.2.2.2
  have hf : T*(N^2*L*q.B) ≤ q.k := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hh
  have hs : N^2 ≤ N^2*L*q.B := (Nat.le_mul_of_pos_right _ hl).trans
    (Nat.le_mul_of_pos_right _ hb)
  have hw : 8*(q.B*N) ≤ q.k := by
    have hx : q.B*N ≤ N^2*L*q.B := by
      rw [Nat.mul_comm q.B]
      exact Nat.mul_le_mul_right _ ((Nat.le_self_pow (by decide) N).trans
        (Nat.le_mul_of_pos_right _ hl))
    exact (Nat.mul_le_mul (by unfold T price; omega) hx).trans hf
  obtain ⟨h₁,h₂⟩ := floor_ok q hw
  refine ⟨h₁,(Nat.mul_le_mul (by unfold T price;omega) hs).trans hf,?_,?_⟩
  · have ht : N ≤ 2^(7*L) :=
      (show N ≤ 2*N by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
        (Nat.pow_le_pow_right (by decide) (show L ≤ 7*L by omega)))
    have hr : 2*N*(reserve Z*q.B*N*L) ≤ 2*N*q.m := by
      refine le_trans ?_ (hf.trans h₂)
      rw [show 2*N*(reserve Z*q.B*N*L) = 2*reserve Z*(N^2*L*q.B) by ring]
      exact Nat.mul_le_mul_right _ (by unfold T price Z; omega)
    have u := absorb hb hz hn hl ht (Nat.le_of_mul_le_mul_left hr (by omega))
    change 2^20*G*(N*(C*q.B*q.J)) ≤ q.m
    exact le_trans (le_of_eq (show 2^20*G*(N*(C*q.B*q.J)) = Z*q.B*N*q.J by
      unfold Z bank; ring)) u
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*N)
  refine le_trans ?_ (hh.trans h₂)
  rw [show 2*N*(2^20*G*q.ρ) = 2^21*G*(N*q.ρ) by ring]
  exact Nat.mul_le_mul (by unfold T price;omega) (Nat.le_add_left _ _)

end PolylogExtractors.Expanded.Cost

end

/-! ## Room for the affine suffix, observation and rational comparisons -/

section

namespace PolylogExtractors.Expanded.Cost
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

/-- Bounds ensuring the plan can afford rational tests when `2k ≤ n`. -/
structure Capacity (p : Plan) (R D G n₀ : ℕ) : Prop where
  ready : p.Setup
  fixedCost : fixed R D G n₀*(p.t+1)^2 ≤ p.k
  high : 2*p.k ≤ p.n
  rank : p.ρ ≤ p.n
  pairs : p.t+1 ≤ p.k
  room : 256*G*(scale p.n+(tested p+1)) ≤ p.m/4

theorem capacity (hc : 1200 ≤ C) (hg : 1 ≤ G)
    (h : valid (price R D G C n₀) v) :
    Capacity (spec v C) R D G n₀ := by
  let q := spec v C
  obtain ⟨hu,hf,hd,hr⟩ := spend (by omega : 1 ≤ C) hg h
  have hk : 2*q.k ≤ q.n := h.2.1
  have hw : 1200*q.B ≤ q.d :=
    (Nat.mul_le_mul_right q.B hc).trans (Nat.le_mul_of_pos_right _ (show 0 < q.J by
      unfold Plan.J; omega))
  have ht : scale q.n + 1 ≤ (q.t+1)*q.d := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos q.t))
    have := q.basic
    unfold Plan.B at *
    omega
  have ha : q.a₀ = 32*((q.t+1)*q.d) := by unfold Plan.a₀ Plan.e; ring
  have hl : tested q = 36*((q.t+1)*q.d) + 2*q.ρ := by
    unfold tested
    rw [ha]
    change (2*q.t+1+1)*(q.d+q.d) + 2*q.ρ + 32*((q.t+1)*q.d) = _
    ring
  change 2^20*G*((q.t+1)*q.d) ≤ q.m at hd
  change 2^20*G*q.ρ ≤ q.m at hr
  change q.t+1 ≤ q.k at hu
  rw [Nat.mul_assoc] at hd hr
  have hm := Nat.le_mul_of_pos_left ((q.t+1)*q.d) hg
  have hb : q.Setup := by
    refine ⟨h.1,by have : 2*v.k ≤ v.n := h.2.1;exact show v.k ≤ v.n by omega,
      h.2.2.2.1,h.2.2.1,by omega,?_,by omega⟩
    unfold Plan.u
    omega
  refine ⟨hb,hf,hk,?_,hu,?_⟩
  · change q.ρ ≤ q.n
    have := Nat.le_mul_of_pos_left q.ρ hg
    have := hb.valid_m
    omega
  change 256*G*(scale q.n+(tested q+1)) ≤ q.m/4
  have hx := Nat.mul_le_mul_left G (show scale q.n+(tested q+1) ≤
      37*((q.t+1)*q.d)+2*q.ρ by omega)
  rw [Nat.mul_add G (37*_),
    Nat.mul_left_comm G 37,Nat.mul_left_comm G 2] at hx
  rw [Nat.mul_assoc]
  omega

end PolylogExtractors.Expanded.Cost

end

/-! ## Field size and degree bounds for all rational changes -/

section

namespace PolylogExtractors.Expanded.Cost.Capacity
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

variable (b : Capacity p R D G n₀)
include b

theorem baseline : fixed R D G n₀ ≤ p.n := by
  have u := Nat.le_mul_of_pos_right (fixed R D G n₀)
    (Nat.pow_pos (Nat.succ_pos p.t) (n:=2))
  exact (u.trans b.fixedCost).trans (by have := b.high;omega)

omit b in
theorem count_le : count D p.t ≤ poles D*(p.t+1) := by
  unfold count poles
  rw [Nat.add_mul,one_mul,show 2*(p.t+1)*Poles.limit D = 2*Poles.limit D*(p.t+1) by ring]
  omega

theorem total : count D p.t ≤ p.n := by
  have u := b.fixedCost
  refine (count_le (D := D) (p := p)).trans
    ((Nat.mul_le_mul (by unfold fixed;omega : poles D ≤ fixed R D G n₀)
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans ?_)
  have := b.high
  omega

theorem poles_fit (hd : 1 ≤ D) : Poles.Room (menu p.n R) D (count D p.t) := by
  refine ⟨hd,Nat.succ_pos _,?_⟩
  have hx := Nat.mul_le_mul_left (2^R*Poles.cost D)
    (Nat.pow_le_pow_left (count_le (D := D) (p := p)) 2)
  rw [mul_pow (poles D),← Nat.mul_assoc, Nat.mul_assoc (2^R) (Poles.cost D)] at hx
  apply Nat.lt_of_mul_lt_mul_left (a:=2^R)
  refine lt_of_lt_of_le ?_ (menu_width p.n R)
  have hz := b.fixedCost
  have hm := Nat.mul_le_mul_right ((p.t+1)^2)
    (show 2^R*Poles.cost D*poles D^2 ≤ fixed R D G n₀ by unfold fixed;omega)
  have := b.high
  have := b.pairs
  omega

theorem degree :
    (p.need.R+1)*count D p.t*D*count D p.t ≤ p.n^8 := by
  have hn : 1 ≤ p.n := by have := b.ready.many;omega
  have hh : p.need.R+1 ≤ p.n := by
    change 2*p.t+1+1 ≤ p.n
    have := b.high
    have := b.pairs
    omega
  have hd : D ≤ p.n := by have := b.baseline;unfold fixed at *;omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh b.total) hd) b.total).trans
    ((le_of_eq (show p.n*p.n*p.n*p.n = p.n^4 by ring)).trans
      (Nat.pow_le_pow_right hn (by decide)))

end PolylogExtractors.Expanded.Cost.Capacity

end

/-! ## The two discarded masses in the comparison -/

section

namespace PolylogExtractors.Expanded.Cost.Capacity
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

variable (b : Capacity p R D G n₀)
include b

theorem large : 4*G ≤ p.n ∧ n₀ ≤ p.n := by
  have := b.baseline
  unfold fixed at *
  omega

theorem small : 4*p.m ≤ p.n := by
  have := b.ready.valid_m
  have := b.high
  omega

theorem tail (hg : 1 ≤ G) :
    p.need.R*(D+1)*2^(tested p+1) ≤ 2^(target p.n G) := by
  have hn : p.n ≤ 2^scale p.n := by
    refine (show p.n ≤ 2*p.n by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hi : p.need.R ≤ p.n := by
    change 2*p.t+1 ≤ p.n
    have := b.high
    have := b.pairs
    omega
  have hd : D+1 ≤ p.n := by have := b.baseline; unfold fixed at *; omega
  have hu := b.room
  rw [Nat.mul_assoc] at hu
  have := b.small
  have := Nat.le_mul_of_pos_left (scale p.n+(tested p+1)) hg
  refine (Nat.mul_le_mul_right (2^(tested p+1))
    (Nat.mul_le_mul (hi.trans hn) (hd.trans hn))).trans ?_
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold target;omega)

theorem budget (g : Margins γ G) (s : Size R G n₀) (hd : 1 ≤ D) :
    Budget p R G D (count D p.t) (target p.n G) := by
  have h := g.field_space s b.large.1 b.large.2 (w:=p.n) le_rfl (Nat.le_succ _)
  have := b.small
  refine ⟨⟨s.pos,h.1,h.2,by omega,b.room⟩,?_,b.poles_fit hd,?_,b.degree,b.tail s.pos⟩
  · have := b.ready.ordered
    omega
  change (2*p.t+1)*Poles.limit D < 2*(p.t+1)*Poles.limit D + 1
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))

end PolylogExtractors.Expanded.Cost.Capacity

end
