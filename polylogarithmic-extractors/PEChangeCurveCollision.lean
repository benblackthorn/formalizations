module

public import PEChangeCurveLogic

public section
noncomputable section

/-! # Fine rank for a binary conjunction and a bounded arity list -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}
variable {A B : X → Y → Prop} {h v w : ℕ}

@[expose] def join (v w : ℕ) := (v+w+1)*2+1

theorem Fine.and (a : Fine n A (h+2) v) (b : Fine n B (h+2) w) :
    Fine n (fun x y => A x y ∧ B x y) h (join v w) := by
  apply (Fine.all (fun i : Bool => if i then A else B) (by simp : Fintype.card Bool ≤ 2)
    (j:=h) (v:=v+w) (n:=n) ?_).congr
  · simp [and_comm]
  intro i
  cases i
  · exact b.mono (by omega) (by omega)
  exact a.mono (by omega) (by omega)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## A disjoint split at the large fibers of one map -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

/-- Every remaining fiber has at most this fraction of the original mass. -/
@[expose] def small (k : ℕ) (f : X → Word n) (A R : Finset X) :=
  ∀ u, 2^k * (R.filter (fun x => f x = u)).card ≤ A.card

private theorem count_fibers (A : Finset X) (f : X → Word n) (J : Finset (Word n))
    (b : ∀ t ∈ J, A.card < 2^k * (A.filter (fun x => f x = t)).card) :
    (∑ t ∈ J, (A.filter (fun x => f x = t)).card) ≤ A.card ∧ J.card ≤ 2^k := by
  have a : (∑ t ∈ J, (A.filter (fun x => f x = t)).card) ≤ A.card := by
    refine (sum_le_sum_of_subset (subset_univ J)).trans_eq ?_
    simpa using sum_fiberwise A f (fun _ => (1:ℕ))
  refine ⟨a,?_⟩
  rcases J.eq_empty_or_nonempty with rfl|e
  · simp
  have t := sum_lt_sum_of_nonempty e b
  rw [← mul_sum,sum_const,smul_eq_mul] at t
  exact (Nat.lt_of_mul_lt_mul_right (t.trans_le (Nat.mul_le_mul_left _ a))).le

theorem remove_large (A : Finset X) (f : X → Word n) (w : X → ℝ)
    {U V : ℝ} (u : 0 ≤ U) (v : 0 ≤ V)
    (h : ∀ N : Finset X, N ⊆ A → ∀ i, (∀ x ∈ N, f x = i) →
      |∑ x ∈ N, w x| ≤ N.card*U + V) :
    ∃ R ⊆ A, small k f A R ∧ |∑ x ∈ A, w x| ≤ |∑ x ∈ R, w x| + (A.card*U + 2^k*V) := by
  let M t := A.filter fun x => f x = t
  let J := univ.filter fun t => A.card < 2^k * (M t).card
  let R := A.filter fun x => f x ∉ J
  obtain ⟨s,a⟩ := count_fibers (k := k) A f J (fun _ ht => (mem_filter.mp ht).2)
  refine ⟨R,filter_subset _ _,?_,?_⟩
  · intro i
    by_cases e : i ∈ J
    · have t : R.filter (fun x => f x = i) = ∅ := by
        ext x
        simp only [R,mem_filter,notMem_empty,iff_false]
        exact fun b => b.1.2 (b.2.symm ▸ e)
      simp [t]
    have b : 2^k * (M i).card ≤ A.card := by simpa [J] using e
    exact (Nat.mul_le_mul_left _ (card_le_card
      (filter_subset_filter _ (show R ⊆ A from filter_subset _ _)))).trans b
  have c : ∑ x ∈ A, w x = (∑ x ∈ R, w x) + ∑ t ∈ J, ∑ x ∈ M t, w x := by
    rw [← sum_filter_add_sum_filter_not A (fun x => f x ∈ J) w,add_comm]
    congr 1
    simp only [M,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp
  have l (t) (_ : t ∈ J) : |∑ x ∈ M t, w x| ≤ (M t).card*U + V :=
    h _ (filter_subset _ _) _ (fun x hx => (mem_filter.mp hx).2)
  rw [c]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum l).trans ?_)
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,← Nat.cast_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast s) u)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast a) v)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## The terminal comparison with the first name -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

theorem empty_compare [Fintype I] [Nonempty X] [Nonempty Y] (h : cap A q.l S.k)
    (u : cap B q.r S.k) (s : Fintype.card I ≤ S.R) (c : Screen S.call
      (fun x y => q.context x y ∧ D x y))
    (l : q.excludes D A B) (T : Wheel n e) (b : I → Word e → Prop) :
    |box A B (q.score T ∅ b D)| ≤ A.card * B.card * (2*S.ε) := by
  let F (_ : Y) (a : I → Word d) (z : Word d) :=
    if ∀ i, q.tag i (a i) then hit q.target z else 0
  have w (y : Y) (a : I → Word d) : Weight (F y a) := by
    intro z
    dsimp [F]
    split
    · rw [abs_of_nonneg (hit_bound q.target z).1]
      exact (hit_bound q.target z).2
    simp
  apply compare (p := S.call) h u S.correct s q.f q.g _ c F w
  intro x hx y hy
  unfold Wheel.call
  by_cases mask : D x y
  · have z : ∀ i, q.f i x + q.g i y ≠ q.l x + q.r y := l x hx y hy mask
    by_cases tag : q.core x y
    · unfold core at tag
      simp [score,F,core,slope,origin,colors,atSite,mask,Ne,
        show ∀ i, ¬q.f i x + q.g i y = q.l x + q.r y from z,show ∀ i,
        q.tag i (S.G (q.f i x + q.g i y)) from tag]
    unfold core at tag
    have u : ¬∀ i, q.tag i (S.G (q.f i x + q.g i y)) := tag
    simp [score,F,core,atSite,u,Avg.czero]
  simp [score,mask]

theorem box_unit (F : X → Y → ℝ) (h : ∀ x y, |F x y| ≤ 1) :
    |box A B F| ≤ A.card * B.card := by
  unfold box
  apply (abs_sum_le_sum_abs _ _).trans
  have v (x : X) : |∑ y ∈ B, F x y| ≤ B.card := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := B) (fun y _ => h x y)
  simpa using sum_le_sum (s := A) (fun x _ => v x)

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## Comparison budgets for small or capped subcollections -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

variable {A R : Finset X} {B U : Finset Y} {f : X → Word n}

theorem small.capped (h : small (k+j) f A R) :
    cap R f k ∨ (R.card:ℝ) ≤ A.card * (1/2^j) := by
  by_cases a : 2^j*R.card ≤ A.card
  · right
    rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast a
  left
  intro u
  have e := h u
  rw [add_comm,pow_add,mul_assoc] at e
  exact_mod_cast Nat.le_of_mul_le_mul_left
    (e.trans (le_of_not_ge a)) (by positivity : 0 < 2^j)

@[expose] def fee (δ L : ℝ) (A : Finset X) (B : Finset Y) :=
  A.card * B.card * δ + (A.card+B.card)*L

theorem fee_nonneg {δ L : ℝ} (d : 0 ≤ δ) (l : 0 ≤ L) (A : Finset X) (B : Finset Y) :
    0 ≤ fee δ L A B := by unfold fee; positivity

theorem fee_le {δ L : ℝ} (d : 0 ≤ δ) (l : 0 ≤ L)
    (a : R ⊆ A) (b : U ⊆ B) : fee δ L R U ≤ fee δ L A B := by
  have hr : (R.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card a
  have hu : (U.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card b
  unfold fee
  gcongr

theorem short_side (F : X → Y → ℝ) (h : ∀ x y, |F x y| ≤ 1) {δ : ℝ}
    (p : 0 ≤ δ) (a : R ⊆ A) (b : U ⊆ B)
    (r : (R.card:ℝ) ≤ A.card*δ ∨ (U.card:ℝ) ≤ B.card*δ) :
    |box R U F| ≤ A.card*B.card*δ := by
  apply (Chart.box_unit F h).trans
  have hr : (R.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card a
  have hu : (U.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card b
  rcases r with c | c
  · rw [mul_right_comm]
    exact mul_le_mul c hu (by positivity) (by positivity)
  rw [mul_assoc]
  exact mul_le_mul hr c (by positivity) (by positivity)

theorem terminal_short (F : X → Y → ℝ) (h : ∀ x y, |F x y| ≤ 1) (A : Finset X)
    (B : Finset Y) (k : ℕ) (e : ¬ (2^k ≤ A.card ∧ 2^k ≤ B.card)) :
    |box A B F| ≤ (A.card+B.card)*2^k := by
  apply (Chart.box_unit F h).trans
  by_cases t : 2^k ≤ A.card
  · have c : (B.card:ℝ) ≤ 2^k := by exact_mod_cast (le_of_not_ge fun r => e ⟨t,r⟩)
    exact mul_le_mul (by simp) c (by positivity) (by positivity)
  have c : (A.card:ℝ) ≤ 2^k := by exact_mod_cast le_of_not_ge t
  rw [mul_comm]
  exact mul_le_mul (by simp) c (by positivity) (by positivity)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Removing heavy endpoints of a single color, one side at a time -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

@[expose] def Fixed (A : Finset X) (f : X → Word n) := ∃ z, ∀ x ∈ A, f x = z

theorem remove_both (A : Finset X) (B : Finset Y) (F : X → Y → ℝ)
    (f : X → Word n) (g : Y → Word n) {δ L : ℝ} (d : 0 ≤ δ) (l : 0 ≤ L)
    (single : ∀ R ⊆ A, ∀ U ⊆ B, Fixed R f ∨ Fixed U g → |box R U F| ≤ fee δ L R U)
    (light : ∀ R ⊆ A, ∀ U ⊆ B, small k f A R → small k g B U →
      |box R U F| ≤ ((r:ℝ)+2)*fee δ L A B) :
    |box A B F| ≤ fee (((r:ℝ)+4)*δ) (((r:ℝ)+4)*2^k*L) A B := by
  obtain ⟨R,a,ha,s⟩ := remove_large (k := k) A f (fun x => ∑ y ∈ B, F x y)
    (show 0 ≤ (B.card:ℝ)*δ+L by positivity) (show 0 ≤ (B.card:ℝ)*L by positivity)
    (fun R a z p => by
      apply (single R a B Subset.rfl (.inl ⟨z,p⟩)).trans_eq
      unfold fee
      ring)
  obtain ⟨U,b,hb,t⟩ := remove_large (k := k) B g (fun y => ∑ x ∈ R, F x y)
    (show 0 ≤ (R.card:ℝ)*δ+L by positivity) (show 0 ≤ (R.card:ℝ)*L by positivity)
    (fun U b z p => by
      rw [sum_comm]
      apply (single R a U b (.inr ⟨z,p⟩)).trans_eq
      unfold fee
      ring)
  rw [sum_comm,sum_comm (s := U)] at t
  have j := light R a U b ha hb
  have c : (R.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card a
  have ha' := mul_le_mul_of_nonneg_right c (show 0 ≤ (B.card:ℝ)*δ+2^k*L by positivity)
  have p := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))
  have g := mul_nonneg (show 0 ≤ ((r:ℝ)+3)*(A.card+B.card)*L by positivity) p
  unfold box fee at *
  linarith only [s,t,j,ha',g]

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Replacing the color at a site distinct from the other retained sites -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable {i : I}

@[expose] def alone (q : Chart S I X Y) (i : I) (E : Finset I) (x : X) (y : Y) :=
  ∀ j ∈ E, q.atSite i x y ≠ q.atSite j x y

@[expose] def fluctuation (q : Chart S I X Y) (T : Wheel n e) (i : I)
    (E : Finset I) (b : I → Word e → Prop) (C : X → Y → Prop) (x : X) (y : Y) :=
  if C x y ∧ q.colors T E b x y then
    hit (b i) (T.G (q.atSite i x y)) - avg (hit (b i))
  else 0

theorem fresh [Nonempty X] [Nonempty Y] (u : cap A (q.f i) T.k)
    (v : cap B (q.g i) T.k) (l : E.card ≤ T.R) (b : I → Word e → Prop)
    (h : Screen T.call D) (a : ∀ x y, D x y → q.alone i E x y) :
    |box A B (q.fluctuation T i E b D)| ≤ A.card * B.card * (2*T.ε) := by
  let w (_ : Y) (z : E → Word e) (r : Word e) :=
    if ∀ j : E, b j (z j) then hit (b i) r else 0
  have hw (y : Y) (z : E → Word e) : Weight (w y z) := by
    intro t
    dsimp [w]
    split
    · rw [abs_of_nonneg (hit_bound (b i) t).1]
      exact (hit_bound (b i) t).2
    simp
  apply compare (p := T.call) u v T.correct (show Fintype.card E ≤ T.R by simpa)
    (fun j => q.f j) (fun j => q.g j) _ h w hw
  intro x _ y _
  unfold Wheel.call
  by_cases r : D x y
  · have d (j : E) : ¬ q.f j x + q.g j y = q.f i x + q.g i y :=
      Ne.symm (a x y r j j.property)
    simp only [fluctuation,w,colors,atSite,r,d,Ne,true_and,
      Subtype.forall]
    rw [ite_eq_left (show ∀ a ∈ E, ¬False by simp)]
    split
    · rfl
    rw [Avg.czero,sub_zero]
  simp [fluctuation,r]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## Charging equal color arguments to the first repeated position -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [LinearOrder I] {i : I}

@[expose] def covers (q : Chart S I X Y) (i j : I) (E : Finset I) (x : X) (y : Y) :=
  q.atSite i x y = q.atSite j x y ∧
    ∀ t ∈ E, t < j → q.atSite i x y ≠ q.atSite t x y

theorem alternative (q : Chart S I X Y) (i : I) (E : Finset I) (x : X) (y : Y) :
    q.alone i E x y ∨ ∃ j ∈ E, q.covers i j E x y := by
  let U := E.filter fun j => q.atSite i x y = q.atSite j x y
  by_cases a : U.Nonempty
  · let j := U.min' a
    have h := mem_filter.mp (U.min'_mem a)
    refine Or.inr ⟨j,h.1,h.2,fun t ht lt e => ?_⟩
    exact lt.not_ge (U.min'_le t (mem_filter.mpr ⟨ht,e⟩))
  exact Or.inl (fun t ht e => a ⟨t,mem_filter.mpr ⟨ht,e⟩⟩)

theorem unique_cover {x : X} {y : Y} {u w : I}
    (hu : u ∈ E) (hw : w ∈ E) (a : q.covers i u E x y) (b : q.covers i w E x y) : u = w :=
  le_antisymm (le_of_not_gt (fun e => a.2 w hw e b.1)) (le_of_not_gt (fun e => b.2 u hu e a.1))

@[expose] def merge (b : I → Word e → Prop) (i j t : I) (w : Word e) :=
  b t w ∧ (t = j → b i w)

theorem merge_iff {x : X} {y : Y} {u : I} (hu : u ∈ E)
    (c : q.covers i u E x y) (T : Wheel n e) (b : I → Word e → Prop) :
    q.colors T E (merge b i u) x y ↔ q.colors T (insert i E) b x y := by
  simp only [colors,merge,forall_mem_insert,c.1]
  constructor
  · exact fun h => ⟨(h _ hu).2 rfl,fun j a => (h j a).1⟩
  · exact fun h j a => ⟨h.2 j a,fun r => by subst j; exact h.1⟩

theorem cases_score (q : Chart S I X Y) (T : Wheel n e) (i : I) (E : Finset I)
    (b : I → Word e → Prop) (D : X → Y → Prop) (x : X) (y : Y) :
    q.score T (insert i E) b D x y =
      q.score T (insert i E) b (fun u w => D u w ∧ q.alone i E u w) x y +
      ∑ j ∈ E, q.score T E (merge b i j)
        (fun u w => D u w ∧ q.covers i j E u w) x y := by
  rcases q.alternative i E x y with a|⟨j,u,c⟩
  · rw [sum_eq_zero (fun j h => ?_),add_zero]
    · simp [score,a]
    simp [score,show ¬ q.covers i j E x y from fun e => a j h e.1]
  rw [sum_eq_single_of_mem j u]
  · have r : ¬q.alone i E x y := fun a => a j u c.1
    simp [score,r,c,merge_iff u c]
  intro k hk ne
  simp [score,show ¬q.covers i k E x y from fun e => ne (unique_cover hk u e c)]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end
