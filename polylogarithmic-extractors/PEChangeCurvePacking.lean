module

public import PEChangeCurveEasyAnd

public section
noncomputable section

open PolylogExtractors.Labels renaming chunk → fiber

/-! # Choosing a representative of each nonempty fiber for a weighted test -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

/-- A fiber bound giving min-entropy at least `k` for the image of the uniform law
on `A` when `A` is nonempty. -/
@[expose] def cap (A : Finset X) (f : X → Word n) (k : ℕ) :=
  ∀ u, (2:ℝ)^k * ((A.filter (fun x => f x = u)).card:ℝ) ≤ A.card

/-- On the support of `μ`, `σ` chooses a preimage under `f` inside `A`. -/
@[expose] def lifts (A : Finset X) (f : X → Word n)
    (μ : Word n → ℝ) (σ : Word n → X) :=
  ∀ x, μ x ≠ 0 → σ x ∈ A ∧ f (σ x) = x

theorem injective_cap {A : Finset X} {f : X → Word n}
    (i : Function.Injective f) (h : 2^k ≤ A.card) : cap A f k := by
  intro u
  have a : (A.filter (fun x => f x = u)).card ≤ 1 :=
    card_le_one.mpr (fun _ hx _ hy => i ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  exact_mod_cast (Nat.mul_le_mul_left (2^k) a).trans ((Nat.mul_one _).le.trans h)

theorem image_bound [Nonempty X] {A : Finset X} {f : X → Word n}
    (u : cap A f k) (w : X → ℝ) {L : ℝ}
    (v : ∀ (μ : Word n → ℝ), Source μ k → ∀ σ, lifts A f μ σ →
      |∑ x, μ x * w (σ x)| ≤ L) :
    |∑ a ∈ A, w a| ≤ A.card * L := by
  rcases A.eq_empty_or_nonempty with rfl|h
  · simp
  let μ := fun x => ((A.filter (fun a => f a = x)).card:ℝ)/A.card
  have p : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr h
  have a : Source μ k := by
    apply Tables.cap A f p (B := A.card/(2:ℝ)^k)
    · intro x
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact u x
    exact (mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)).le
  have t (σ : Word n → X)
      (e : ∀ x ∈ A, σ (f x) ∈ A ∧ f (σ (f x)) = f x) :
      |∑ y, ((A.filter (fun x => f x = y)).card:ℝ)*w (σ y)| ≤ A.card * L := by
    have g := v μ a σ (by
      intro y hy
      by_cases l : (A.filter (fun x => f x = y)).Nonempty
      · obtain ⟨z,r⟩ := l
        obtain ⟨s,rfl⟩ := mem_filter.mp r
        exact e z s
      exact (hy (by simp [μ,not_nonempty_iff_eq_empty.mp l])).elim)
    simp only [μ,div_mul_eq_mul_div,← sum_div,abs_div,abs_of_pos p] at g
    rw [mul_comm]
    exact (div_le_iff₀ p).mp g
  obtain ⟨σ,s,c⟩ := Tables.representatives A f w
  obtain ⟨τ,o,e⟩ := Tables.representatives A f (fun x => -w x)
  simp only [mul_neg,sum_neg_distrib] at e
  exact abs_le.mpr ⟨(abs_le.mp (t τ o)).1.trans (neg_le_neg_iff.mp e),
    c.trans (abs_le.mp (t σ s)).2⟩

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Testing an arbitrary pair of lifted source laws -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

open JointChanges.Compare Tables

/-- Every separate pullback is a conjunction of admissible level tests for the seed. -/
@[expose] def Screen (p : Seed) (C : X → Y → Prop) :=
  ∀ (σ : Word p.n → X) (τ : Word p.n → Y), Gate p (fun x y => C (σ x) (τ y))

/-- Unnormalized sum of `F` over the rectangle `A × B`. -/
@[expose] def box (A : Finset X) (B : Finset Y) (F : X → Y → ℝ) :=
  ∑ x ∈ A, ∑ y ∈ B, F x y

theorem pair_bound [Nonempty X] [Nonempty Y] {A : Finset X} {B : Finset Y}
    {f : X → Word n} {g : Y → Word n}
    (u : cap A f k) (v : cap B g k) (F : X → Y → ℝ) {L : ℝ}
    (r : ∀ μ ν : Word n → ℝ, Source μ k → Source ν k →
      ∀ σ τ, lifts A f μ σ → lifts B g ν τ →
      |∑ x, ∑ y, μ x * ν y * F (σ x) (τ y)| ≤ L) :
    |box A B F| ≤ A.card * B.card * L := by
  rw [box,mul_assoc]
  apply image_bound u
  intro μ hu σ hs
  simp only [mul_sum]
  rw [sum_comm]
  apply image_bound v
  intro ν hv τ ht
  simp only [mul_sum]
  rw [sum_comm]
  simpa only [mul_assoc,mul_left_comm] using r μ ν hu hv σ τ hs ht

theorem compare [Fintype I] [Nonempty X] [Nonempty Y] {A : Finset X} {B : Finset Y}
    {π : X → Word p.n} {φ : Y → Word p.n} {G : Word p.n → Word p.d}
    (u : cap A π p.k) (v : cap B φ p.k) (h : p.joint G)
    (c : Fintype.card I ≤ p.R)
    (f : I → X → Word p.n) (g : I → Y → Word p.n)
    (C : X → Y → Prop) [∀ x y, Decidable (C x y)]
    (b : Screen p C) (T : Y → (I → Word p.d) → Word p.d → ℝ)
    (w : ∀ y d, Weight (T y d))
    (F : X → Y → ℝ)
    (e : ∀ x ∈ A, ∀ y ∈ B, F x y =
      if C x y ∧ ∀ i, f i x + g i y ≠ π x + φ y then
        let a := T y (fun i => G (f i x + g i y))
        a (G (π x+φ y)) - avg a
      else 0) :
    |box A B F| ≤ A.card * B.card * (2*(1/2^p.a)) := by
  apply pair_bound u v
  intro μ ν a d σ τ s t
  have m := (test p h a d c (fun i => f i ∘ σ) (fun i => g i ∘ τ)
    (T := T ∘ τ) (fun _ => w _) _ (b σ τ)).plain
  apply le_trans _ m
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases j : μ x = 0
  · simp [j]
  by_cases l : ν y = 0
  · simp [l]
  rw [e _ (s x j).1 _ (t y l).1,(s x j).2,(t y l).2]
  simp only [changeView,Function.comp_apply,ite_and,mul_ite,mul_zero]

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Short seeds whose own level sets have controlled probabilistic rank -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

/-- Parameters for the logarithmic branch of the seed construction. -/
abbrev SeedDomain (C : ℕ) :=
  {p : Seed // 1 ≤ p.n ∧ 1 ≤ p.d ∧ p.k ≤ p.n ∧ C*p.price*(p.ρ+scale p.n^2)^2 ≤ p.k}

/-- Uniform joint seed family with probabilistic rank bounds for every Boolean output test. -/
structure RankSeed where
  /-- Constant shared by the entropy hypothesis and the log rank conclusion. -/
  C : ℕ
  pos : 1 ≤ C
  /-- Seed generator for each admissible parameter choice, evaluated on the input sum. -/
  G : (j : SeedDomain C) → Word j.val.n → Word j.val.d
  guarantee : ∀ i : SeedDomain C, i.val.joint (G i)
  low : ∀ (i : SeedDomain C) (A : Word i.val.d → Prop),
    Low (fun x y => sign (A (G i (x+y)))) (C*i.val.k)
  program : Program (fun z : (i : SeedDomain C) × Word i.val.n => z.1.val.n)
    (fun z => registers (z.1.val.args ++ [number z.2]))
    (fun z => number (G z.1 z.2))

end PolylogExtractors.ChangeCurve

end

/-! ## How a seed accounts for ordinary predicates and additional observation levels -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

open Predict JointChanges.Compare
variable {C D : X → Y → Prop} {v u : ℕ}

/-- The context remains admissible after adjoining any `Easy` predicate of exponent `u`. -/
@[expose] def Accepts (p : Seed) (C : X → Y → Prop) (u : ℕ) :=
  ∀ D : X → Y → Prop, Easy p.n D u → Screen p (fun x y => C x y ∧ D x y)

theorem Easy.level (e : Easy p.n D v) (cost : 32*(v+1) ≤ p.ρ+1)
    (σ : Word p.n → X) (τ : Word p.n → Y) :
    LevelTest (fun x y => sign (D (σ x) (τ y))) p.ρ 4 := by
  refine ⟨test_sign _,?_⟩
  obtain ⟨Ω,i,b,M,hb,hs,hM,he⟩ := amplify_rank (e σ τ) (by decide : 1 ≤ 4)
  exact ⟨Ω,i,b,M,hb,hs,fun t => (hM t).trans (Nat.pow_le_pow_right (by decide)
    (by omega)),by simpa only [one_div] using he⟩

theorem Easy.screen (e : Easy p.n C u) (cost : 32*(u+1) ≤ p.ρ+1) : Screen p C := by
  intro σ τ
  exact JointChanges.Compare.single p _ le_rfl (by unfold scale; omega) (e.level cost σ τ)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## One first-seed discrepancy in the presence of a list of reports -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

/-- A short seed with all of its comparison parameters. -/
structure Wheel (n d : ℕ) where
  /-- Generator applied to the original and substituted sums. -/
  G : Word n → Word d
  /-- Required min-entropy of each summand for the comparison. -/
  k : ℕ
  /-- Exponent of the error bound for the joint seed. -/
  a : ℕ
  /-- Maximum number of substituted evaluations retained in the comparison. -/
  R : ℕ
  /-- Rank parameter for the level signs in a product test. -/
  ρ : ℕ
  correct : Seed.joint ⟨n,k,a,d,R,ρ⟩ G

/-- Bundle the generator’s dimensions and comparison bounds into a seed request. -/
@[expose] def Wheel.call (S : Wheel n d) : Seed := ⟨n,S.k,S.a,d,S.R,S.ρ⟩
/-- Error allowance `1 / 2^S.a` for one joint seed comparison. -/
@[expose] def Wheel.ε (S : Wheel n d) : ℝ := 1/2^S.a
theorem Wheel.pos (S : Wheel n d) : 0 < S.ε := by unfold ε; positivity

/-- Indicator of `P` at `z` with values in the reals. -/
@[expose] def hit {α : Type} (P : α → Prop) (z : α) : ℝ := if P z then 1 else 0

theorem hit_bound {α : Type} (P : α → Prop) (z : α) : 0 ≤ hit P z ∧ hit P z ≤ 1 := by
  unfold hit
  split <;> simp

theorem avg_hit_bound (P : Word d → Prop) : 0 ≤ avg (hit P) ∧ avg (hit P) ≤ 1 :=
  ⟨Avg.nonneg (fun z => (hit_bound P z).1),Avg.le (fun z => (hit_bound P z).2)⟩

/-- A distinguished sum and the sites whose tags are tested. -/
structure Chart (S : Wheel n d) (I X Y : Type) where
  /-- First input’s contribution to the distinguished sum. -/
  l : X → Word n
  /-- Second input’s contribution to the distinguished sum. -/
  r : Y → Word n
  /-- Left contribution to each of the retained site arguments. -/
  f : I → X → Word n
  /-- Right contribution to each of the retained site arguments. -/
  g : I → Y → Word n
  /-- Joint event retained throughout the comparisons, such as prescribed observation values. -/
  context : X → Y → Prop
  /-- Predicate imposed on the first generator’s output at each retained site. -/
  tag : I → Word d → Prop
  /-- Predicate whose bias is measured at the distinguished sum. -/
  target : Word d → Prop

namespace Chart
variable {S : Wheel n d} {e : ℕ} (q : Chart S I X Y)

/-- Distinguished argument formed by adding the two original contributions. -/
@[expose] def origin (x : X) (y : Y) := q.l x + q.r y
/-- Argument obtained from the substituted contributions at site `i`. -/
@[expose] def atSite (i : I) (x : X) (y : Y) := q.f i x + q.g i y
/-- The first generator’s outputs satisfy all prescribed site predicates. -/
@[expose] def core (x : X) (y : Y) := ∀ i, q.tag i (S.G (q.atSite i x y))
/-- Original target indicator centered at its probability under a uniform seed word. -/
@[expose] def slope (x : X) (y : Y) := hit q.target (S.G (q.origin x y)) - avg (hit q.target)

/-- The second generator satisfies the prescribed color tests at sites in `E`. -/
@[expose] def colors (T : Wheel n e) (E : Finset I) (b : I → Word e → Prop)
    (x : X) (y : Y) := ∀ i ∈ E, b i (T.G (q.atSite i x y))

/-- Centered target indicator restricted by the context, auxiliary event, tags and retained
colors. -/
@[expose] def score (T : Wheel n e) (E : Finset I) (b : I → Word e → Prop)
    (D : X → Y → Prop) (x : X) (y : Y) : ℝ :=
  if q.context x y ∧ D x y ∧ q.core x y ∧ q.colors T E b x y then q.slope x y else 0

/-- Wherever `D` holds in the rectangle, every site avoids the distinguished argument. -/
@[expose] def excludes (D : X → Y → Prop) (A : Finset X) (B : Finset Y) :=
  ∀ x ∈ A, ∀ y ∈ B, D x y → ∀ i, q.atSite i x y ≠ q.origin x y

theorem unit (T : Wheel n e) (E : Finset I) (b : I → Word e → Prop)
    (D : X → Y → Prop) (x : X) (y : Y) : |q.score T E b D x y| ≤ 1 := by
  unfold score
  split
  · unfold slope
    rw [abs_le]
    obtain ⟨a,u⟩ := hit_bound q.target (S.G (q.origin x y))
    obtain ⟨v,h⟩ := avg_hit_bound q.target
    constructor <;> linarith
  simp

end Chart

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Subdividing hash fibers without discarding any points -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Blocks

variable {X C : Type} [Fintype X] [Fintype C] {A : Finset X} {H : X → C} {R : ℕ}

/-- Hash value and block index, allowing one extra block per fiber beyond full groups. -/
abbrev Column (A : Finset X) (H : X → C) (R : ℕ) :=
  Σ c : C, Fin ((fiber A H c).card / R + 1)

omit [Fintype X] in
theorem counts (A : Finset X) (H : X → C) :
    ∑ c, (fiber A H c).card = A.card :=
  (card_eq_sum_card_fiberwise (f:=H) (s:=A) (t:=univ)
    (fun _ _ => mem_univ _)).symm

omit [Fintype X] in
theorem card_eq (A : Finset X) (H : X → C) (R : ℕ) :
    Fintype.card (Column A H R) =
      Fintype.card C + ∑ c, (fiber A H c).card / R := by
  simp [Column,Fintype.card_sigma,sum_add_distrib,add_comm]

omit [Fintype X] in
theorem card_bounds (A : Finset X) (H : X → C) (R : ℕ) :
    Fintype.card C ≤ Fintype.card (Column A H R) ∧
    Fintype.card (Column A H R) ≤ Fintype.card C + A.card / R := by
  rw [card_eq]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left ?_ _⟩
  rcases R.eq_zero_or_pos with rfl|r
  · simp
  rw [Nat.le_div_iff_mul_le r,sum_mul,← counts A H]
  exact sum_le_sum fun i _ => Nat.div_mul_le_self _ _

theorem fits (e : 2*Fintype.card C ≤ Fintype.card X) (r : 2 ≤ R)
    (A : Finset X) (H : X → C) :
    Fintype.card (Column A H R) ≤ Fintype.card X := by
  have b := Nat.div_mul_le_self A.card R
  have a := card_le_univ A
  have t := Nat.mul_le_mul_left (A.card/R) r
  exact (card_bounds A H R).2.trans (by omega)

omit [Fintype X] [Fintype C] in
theorem encoding (A : Finset X) (H : X → C) (r : 1 ≤ R) :
    ∃ f : A → Column A H R × Fin R, Function.Injective f ∧
      ∀ x, (f x).1.1 = H x.val := by
  have c (i : C) : Fintype.card ↥(fiber A H i) ≤
      Fintype.card (Fin ((fiber A H i).card / R + 1) × Fin R) := by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.lt_mul_div_succ _ r).le.trans_eq (Nat.mul_comm _ _)
  let f := fun i => Classical.choice (Function.Embedding.nonempty_of_card_le (c i))
  let a (x : A) : fiber A H (H x.val) := ⟨x.val,mem_filter.mpr ⟨x.property,rfl⟩⟩
  refine ⟨fun x => (⟨H x.val,(f _ (a x)).1⟩,(f _ (a x)).2),?_,fun _ => rfl⟩
  have u {i j : C} (x : fiber A H i) (y : fiber A H j)
      (e : ((⟨i,(f _ x).1⟩ : Column A H R),(f _ x).2) =
        (⟨j,(f _ y).1⟩,(f _ y).2)) : x.val = y.val := by
    have eq : i=j := congrArg (fun z => z.1.1) e
    subst j
    rw [Prod.mk.injEq,Sigma.mk.injEq] at e
    have c : x = y := (f i).injective (Prod.ext (eq_of_heq e.1.2) e.2)
    rw [c]
  exact fun x y e => Subtype.ext (u (a x) (a y) e)

end PolylogExtractors.ChangeCurve.Blocks

end

/-! ## Padding each address to an injection on all columns -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Blocks

variable {X C : Type} [Fintype X] [Fintype C] {A : Finset X} {H : X → C} {R : ℕ}

/-- Every occupied slot decodes to its original point. Padding the unused slots
    makes the source law at each address a genuine uniform source. -/
structure Pack (A : Finset X) (H : X → C) (R : ℕ) where
  /-- Assign each point a column in its hash fiber and a slot within it. -/
  code : A → Column A H R × Fin R
  /-- Decode a slot across columns injectively, including padding at unused positions. -/
  slot : Fin R → Column A H R → X
  inj : Function.Injective code
  left : ∀ i, Function.Injective (slot i)
  aligns : ∀ x, (code x).1.1 = H x.val
  inverse : ∀ x, slot (code x).2 (code x).1 = x.val

theorem packing (e : 2*Fintype.card C ≤ Fintype.card X) (r : 2 ≤ R)
    (A : Finset X) (H : X → C) : Nonempty (Pack A H R) := by
  obtain ⟨f,a,c⟩ := encoding A H (show 1 ≤ R by omega)
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le (fits e r A H)
  have t (i : Fin R) : ∃ u : Column A H R → X, Function.Injective u ∧
      ∀ x : A, (f x).2 = i → u (f x).1 = x.val := by
    let B := {x : A // (f x).2 = i}
    let g := fun x : B => k (f x.val).1
    have m : Function.Injective g := by
      intro x y b
      exact Subtype.ext (a (Prod.ext (k.injective b) (x.property.trans y.property.symm)))
    obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair g (fun x : B => x.val.val) m
      (fun _ _ b => Subtype.ext (Subtype.ext b))
    exact ⟨σ ∘ k,σ.injective.comp k.injective,fun x b => h ⟨x,b⟩⟩
  choose u m l using t
  exact ⟨⟨f,u,a,m,c,fun x => l _ x rfl⟩⟩

namespace Pack
variable (p : Pack A H R) {i : Fin R} {b : Column A H R}

/-- The column and slot encode an actual point of `A`. -/
@[expose] def filled (i : Fin R) (b : Column A H R) := (b,i) ∈ Set.range p.code

omit [Fintype X] [Fintype C] in
theorem at_slot (h : p.filled i b) :
    ∃ x : A, p.code x = (b,i) ∧ x.val = p.slot i b := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx,by rw [← p.inverse x,hx]⟩

omit [Fintype X] [Fintype C] in
theorem distinct {j : Fin R} (a : p.filled i b) (d : p.filled j b)
    (e : p.slot i b = p.slot j b) : i = j := by
  obtain ⟨x,hx,gx⟩ := p.at_slot a
  obtain ⟨y,hy,gy⟩ := p.at_slot d
  have v : x = y := Subtype.ext (gx.trans (e.trans gy.symm))
  exact congrArg Prod.snd (hx.symm.trans ((congrArg p.code v).trans hy))

end Pack

end PolylogExtractors.ChangeCurve.Blocks

end
