module

public import PEChangeCurveCollision

public section
noncomputable section

/-! # The cost of a first collision or a condition on a single side -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

@[expose] def clause (r : ℕ) := both 7 (price r 7)
theorem clause_basic (r : ℕ) : 7 ≤ clause r := by unfold clause both price; omega

theorem pair_easy (q : Chart S I X Y) (i j : I) :
    Easy n (fun x y => q.atSite i x y = q.atSite j x y) 7 := by
  apply (Easy.eq (fun x => q.f i x-q.f j x) (fun y => q.g j y-q.g i y)).congr
  intro x y
  rw [sub_eq_sub_iff_add_eq_add,add_comm (q.g j y)]
  rfl

theorem alone_easy (q : Chart S I X Y) (i : I) (s : E.card ≤ r) :
    Easy n (q.alone i E) (clause r) := by
  apply (Easy.on E _ s (fun j _ => (q.pair_easy i j).neg)).mono
  unfold clause both price
  omega

theorem covers_easy [LinearOrder I] (q : Chart S I X Y) (i j : I) (s : E.card ≤ r) :
    Easy n (q.covers i j E) (clause r) := by
  apply (q.pair_easy i j).and
  refine Easy.on E _ s (fun u _ => ?_)
  by_cases h : u < j
  · simpa [h] using (q.pair_easy i u).neg
  simpa [h] using Easy.constant (X := X) (Y := Y) (n := n) True 7

@[expose] def charge (r v : ℕ) : ℕ → ℕ
  | 0 => v
  | j+1 => both (charge r v j) (clause r)

theorem charge_mono (r v : ℕ) : Monotone (charge r v) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [charge]
  unfold both price
  omega

theorem add_clause {P : X → Y → Prop} (a : Easy n D (charge r v j))
    (b : Easy n P (clause r)) : Easy n (fun x y => D x y ∧ P x y) (charge r v (j+1)) := by
  rw [charge]
  exact a.and b

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## An independent color in a first-name test, including its negative centering term -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

@[expose] def extra (q : Chart S I X Y) (z : Bool) (x : X) (y : Y) :=
  if z then q.target (S.G (q.origin x y)) else True

@[expose] def joint (q : Chart S I X Y) (D : X → Y → Prop) (z : Bool)
    (x : X) (y : Y) :=
  q.context x y ∧ D x y ∧ q.core x y ∧ q.extra z x y

theorem refresh [DecidableEq I] [Nonempty X] [Nonempty Y] {i : I}
    (u : cap A (q.f i) T.k) (v : cap B (q.g i) T.k)
    (l : E.card ≤ T.R) (b : I → Word e → Prop)
    (h : ∀ z, Screen T.call (q.joint D z)) (a : ∀ x y, D x y → q.alone i E x y) :
    |box A B (q.score T (insert i E) b D) -
      avg (hit (b i)) * box A B (q.score T E b D)| ≤
      A.card * B.card * (4*T.ε) := by
  let r z := q.fluctuation T i E b (q.joint D z)
  have w z : |box A B (r z)| ≤ A.card * B.card * (2*T.ε) :=
    fresh u v l b (h z) (fun x y e => a x y e.2.1)
  have e (x : X) (y : Y) :
      q.score T (insert i E) b D x y - avg (hit (b i)) * q.score T E b D x y =
      r true x y - avg (hit q.target) * r false x y := by
    have c : q.colors T (insert i E) b x y ↔ b i (T.G (q.atSite i x y)) ∧ q.colors T E b x y := by
      simp [colors]
    by_cases f : q.context x y ∧ D x y ∧ q.core x y ∧ q.colors T E b x y
    · obtain ⟨j,k,d,t⟩ := f
      by_cases h₁ : q.target (S.G (q.origin x y)) <;>
        by_cases h₂ : b i (T.G (q.atSite i x y)) <;>
        simp [score,r,fluctuation,joint,extra,c,t,d,k,j,slope,hit,h₁,h₂] <;> ring
    have g (z : Bool) : ¬(q.joint D z x y ∧ q.colors T E b x y) :=
      fun h => f ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩
    have u : ¬(q.context x y ∧ D x y ∧ q.core x y ∧ q.colors T (insert i E) b x y) :=
      fun h => f ⟨h.1,h.2.1,h.2.2.1,(c.mp h.2.2.2).2⟩
    simp [score,r,fluctuation,g,u,f]
  rw [show box A B (q.score T (insert i E) b D) - avg (hit (b i)) * box A B (q.score T E b D) =
      box A B (r true) - avg (hit q.target) * box A B (r false) by
    simp only [box,mul_sum,← sum_sub_distrib,e]]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (avg_hit_bound q.target).1]
  have z := mul_le_of_le_one_left (abs_nonneg (box A B (r false))) (avg_hit_bound q.target).2
  linarith only [w true,w false,z]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## Two seed budgets for a bounded number of color disclosures -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

@[expose] def rankPrice (r v w : ℕ) :=
  both (charge r v r) (both (price r w) w)

variable [Fintype I] {w : ℕ}

structure Budget (q : Chart S I X Y) (T : Wheel n e) (r v w : ℕ) : Prop where
  left : Function.Injective q.l
  right : Function.Injective q.r
  sites : Fintype.card I ≤ r
  first : r ≤ S.R
  second : r ≤ T.R
  labels : ∀ P : Word d → Prop, Low (fun x y => sign (P (S.G (x+y)))) w
  outer : Accepts S.call q.context (charge r v r)
  inner : Accepts T.call q.context (rankPrice r v w)

theorem Budget.rank (h : q.Budget T r v w) (s : j ≤ r)
    (b : Easy n D (charge r v j)) (z : Bool) :
    Screen T.call (q.joint D z) := by
  have c : Easy n q.core (price r w) := Easy.all
    (fun i x y => q.tag i (S.G (q.atSite i x y))) h.sites
    (fun i σ τ => Low.pre (h.labels (q.tag i)) (q.f i ∘ σ) (q.g i ∘ τ))
  have t : Easy n (q.extra z) w := by
    cases z
    · exact Easy.constant True w
    exact fun σ τ => Low.pre (h.labels q.target) (q.l ∘ σ) (q.r ∘ τ)
  exact h.inner _ ((b.mono (charge_mono r v s)).and (c.and t))

theorem Budget.screen (h : q.Budget T r v w) (s : j ≤ r)
    (b : Easy n D (charge r v j)) : Screen S.call (fun x y => q.context x y ∧ D x y) :=
  h.outer _ (b.mono (charge_mono r v s))

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## A color constraint becomes an ordinary unary test on a fixed endpoint -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [DecidableEq I] {i : I}

omit [DecidableEq I] in
theorem box_congr {F G : X → Y → ℝ} (p : ∀ x ∈ A, ∀ y ∈ B, F x y = G x y) :
    box A B F = box A B G :=
  sum_congr rfl fun x h => sum_congr rfl (p x h)

omit [DecidableEq I] in
theorem fixed_filter {R : Finset X} {U : Finset Y}
    (c : Fixed R (q.f i) ∨ Fixed U (q.g i)) (b : I → Word e → Prop) (T : Wheel n e) :
    ∃ P : X → Y → Prop, Easy n P (clause r) ∧
      ∀ x ∈ R, ∀ y ∈ U, b i (T.G (q.atSite i x y)) ↔ P x y := by
  rcases c with ⟨z,w⟩|⟨z,w⟩
  · refine ⟨_,(Easy.right (fun y => b i (T.G (z+q.g i y)))).mono (clause_basic r),?_⟩
    intro x hx y _
    rw [atSite,w x hx]
  refine ⟨_,(Easy.left (fun x => b i (T.G (q.f i x+z)))).mono (clause_basic r),?_⟩
  intro x _ y hy
  rw [atSite,w y hy]

theorem fixed_score {R : Finset X} {U : Finset Y}
    (c : Fixed R (q.f i) ∨ Fixed U (q.g i)) (b : I → Word e → Prop) (T : Wheel n e)
    (D : X → Y → Prop) (E : Finset I) :
    ∃ P : X → Y → Prop, Easy n P (clause r) ∧
      box R U (q.score T (insert i E) b D) =
        box R U (q.score T E b (fun x y => D x y ∧ P x y)) := by
  obtain ⟨P,h,w⟩ := fixed_filter (r := r) c b T
  refine ⟨P,h,box_congr ?_⟩
  intro x hx y hy
  simp only [score,colors,forall_mem_insert,w x hx y hy]
  congr 1
  exact propext (by tauto)

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## The paired cost of refreshing a unique color and merging repeated colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [LinearOrder I] {i : I}

theorem cases_box (q : Chart S I X Y) (T : Wheel n e) (i : I) (E : Finset I)
    (b : I → Word e → Prop) (D : X → Y → Prop) (A : Finset X) (B : Finset Y) :
    box A B (q.score T (insert i E) b D) =
      box A B (q.score T (insert i E) b (fun x y => D x y ∧ q.alone i E x y)) +
      ∑ j ∈ E, box A B (q.score T E (merge b i j)
        (fun x y => D x y ∧ q.covers i j E x y)) := by
  unfold box
  simp only [cases_score q T i E b D,sum_add_distrib]
  congr 1
  rw [sum_comm (s := E)]
  exact sum_congr rfl (fun x _ => sum_comm)

theorem small_colors [Nonempty X] [Nonempty Y]
    (u : cap A (q.f i) T.k) (y : cap B (q.g i) T.k)
    (s : E.card ≤ r) (k : r ≤ T.R)
    (h : ∀ z, Screen T.call (q.joint (fun x y => D x y ∧ q.alone i E x y) z))
    (b : I → Word e → Prop) {δ L : ℝ} (d : 4*T.ε ≤ δ) (l : 0 ≤ L)
    (shorter : ∀ c P, Easy n P (clause r) →
      |box A B (q.score T E c (fun x y => D x y ∧ P x y))| ≤ fee δ L A B) :
    |box A B (q.score T (insert i E) b D)| ≤ ((r:ℝ)+2)*fee δ L A B := by
  have d' := (mul_pos (by norm_num : (0:ℝ) < 4) T.pos).le.trans d
  have a := fee_nonneg d' l A B
  rw [cases_box]
  apply (abs_add_le _ _).trans
  have p := (abs_sum_le_sum_abs _ E).trans
    (sum_le_sum (s := E) fun j _ => shorter (merge b i j) _ (q.covers_easy i j s))
  rw [sum_const,nsmul_eq_mul] at p
  have b₁ := p.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast s : (E.card:ℝ) ≤ r) a)
  let U := fun x y => D x y ∧ q.alone i E x y
  have m := refresh u y (s.trans k) b h (fun _ _ t => t.2)
  have j := shorter b _ (q.alone_easy i s)
  have v : |avg (hit (b i)) * box A B (q.score T E b U)| ≤ fee δ L A B := by
    rw [abs_mul,abs_of_nonneg (avg_hit_bound _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (avg_hit_bound _).2).trans j
  have g := abs_sub_abs_le_abs_sub (box A B (q.score T (insert i E) b U))
    (avg (hit (b i)) * box A B (q.score T E b U))
  have f : A.card*B.card*(4*T.ε) ≤ fee δ L A B :=
    (mul_le_mul_of_nonneg_left d (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  linarith only [b₁,m,f,g,v]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## The one-step estimate for removing a retained color -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [LinearOrder I] [Nonempty X] [Nonempty Y] {i : I}

theorem remove (s : E.card ≤ r) (k : r ≤ T.R)
    (h : ∀ z, Screen T.call (q.joint (fun x y => D x y ∧ q.alone i E x y) z))
    (b : I → Word e → Prop) {δ L : ℝ} (d : 4*T.ε ≤ δ) (g : S.ε ≤ δ) (l : 0 ≤ L)
    (shorter : ∀ R ⊆ A, ∀ U ⊆ B, ∀ c P, Easy n P (clause r) →
      |box R U (q.score T E c (fun x y => D x y ∧ P x y))| ≤ fee δ L R U) :
    |box A B (q.score T (insert i E) b D)| ≤
      fee (((r:ℝ)+4)*δ) (((r:ℝ)+4)*2^(T.k+S.a)*L) A B := by
  have d' := S.pos.le.trans g
  apply remove_both A B _ (q.f i) (q.g i) d' l
  · intro R a U h f
    obtain ⟨P,m,z⟩ := fixed_score (r := r) f b T D E
    rw [z]
    exact shorter _ a _ h _ _ m
  intro R a U t u w
  have low : _ := S.pos.le
  have f : A.card * B.card * S.ε ≤ ((r:ℝ)+2)*fee δ L A B := by
    have m : A.card * B.card * S.ε ≤ fee δ L A B :=
      (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact m.trans (le_mul_of_one_le_left (fee_nonneg d' l A B) (by linarith))
  rcases u.capped with c|c
  · rcases w.capped with e|e
    · exact (small_colors c e s k h b d l (shorter _ a _ t)).trans
        (mul_le_mul_of_nonneg_left (fee_le d' l a t) (by positivity))
    exact (short_side _ (q.unit _ _ _ _) low a t (Or.inr e)).trans f
  exact (short_side _ (q.unit _ _ _ _) low a t (Or.inl c)).trans f

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## First-name discrepancy retaining every color under arbitrary substitutions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

@[expose] def discrepancy (S : Wheel n d) (T : Wheel n e) (r j : ℕ) : ℝ :=
  ((r:ℝ)+4)^j * (2*S.ε+4*T.ε)

@[expose] def rent (S : Wheel n d) (T : Wheel n e) (r j : ℕ) : ℝ :=
  (((r:ℝ)+4)*2^(T.k+S.a))^j * 2^S.k

variable [Fintype I] [LinearOrder I] [Nonempty X] [Nonempty Y] {w : ℕ}

theorem retain_colors (h : q.Budget T r v w) (a : E.card+j ≤ r)
    (p : Easy n D (charge r v j)) (l : q.excludes D A B) (b : I → Word e → Prop) :
    |box A B (q.score T E b D)| ≤
      fee (discrepancy S T r E.card) (rent S T r E.card) A B := by
  induction E using Finset.induction_on generalizing j D b A B with
  | empty =>
    simp only [card_empty,discrepancy,rent,pow_zero,one_mul]
    have z := S.pos
    have k := T.pos
    by_cases c : 2^S.k ≤ A.card ∧ 2^S.k ≤ B.card
    · have d := empty_compare (injective_cap h.left c.1) (injective_cap h.right c.2)
        (h.sites.trans h.first) (h.screen (by omega) p) l T b
      exact d.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by positivity : 0 ≤ 4*T.ε)) (by positivity)).trans (le_add_of_nonneg_right
          (by positivity)))
    exact (terminal_short _ (q.unit _ _ _ _) A B S.k c).trans
      (le_add_of_nonneg_left (by positivity))
  | @insert i E f ih =>
    rw [card_insert_of_notMem f] at a ⊢
    have u : E.card ≤ r := by omega
    have g := add_clause p (q.alone_easy i u)
    have z := S.pos
    have k := T.pos
    have m : 2*S.ε+4*T.ε ≤ discrepancy S T r E.card :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
    have d : discrepancy S T r (E.card+1) = ((r:ℝ)+4)*discrepancy S T r E.card := by
      rw [discrepancy,discrepancy,pow_succ',mul_assoc]
    have t : rent S T r (E.card+1) = ((r:ℝ)+4)*2^(T.k+S.a)*rent S T r E.card := by
      rw [rent,rent,pow_succ',mul_assoc]
    rw [d,t]
    apply remove u h.second (h.rank (by omega) g) b
      (by linarith) (by linarith) (by unfold rent; positivity)
    intro R s U y c P w
    exact ih (by omega) (add_clause p w)
      (fun x hx a ha e => l x (s hx) a (y ha) e.1) c

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## A common estimate for the two terms charged by deletion -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

@[expose] def factor (r : ℕ) : ℝ := ((r:ℝ)+4)^r
@[expose] def error (r : ℕ) (S : Wheel n d) := 8*factor r*S.ε
@[expose] def space (r : ℕ) (S : Wheel n d) (T : Wheel n e) :=
  S.k + r*(T.k+S.a) + S.a

theorem factor_pos (r : ℕ) : 0 < factor r := by unfold factor; positivity

theorem rent_le (h : j ≤ r) (S : Wheel n d) (T : Wheel n e) :
    rent S T r j ≤ 2^(space r S T) * (factor r * S.ε) := by
  rw [rent,mul_pow,← pow_mul]
  have m : ((r:ℝ)+4)^j ≤ factor r := pow_le_pow_right₀ (by linarith) h
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left (T.k+S.a) h)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul m u (by positivity) (factor_pos _).le)
    (by positivity : 0 ≤ (2:ℝ)^S.k)).trans_eq
  rw [space,pow_add,pow_add,Wheel.ε,mul_comm (T.k+S.a) r]
  field_simp

theorem price_le (u : j ≤ r) (h : S.a ≤ T.a)
    (x : 2^(space r S T) ≤ A.card) (y : 2^(space r S T) ≤ B.card) :
    fee (discrepancy S T r j) (rent S T r j) A B ≤ A.card * B.card * error r S := by
  have a : T.ε ≤ S.ε :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have p := T.pos
  have q := S.pos
  have m : ((r:ℝ)+4)^j ≤ factor r := pow_le_pow_right₀ (by linarith) u
  have b : discrepancy S T r j ≤ factor r * (6*S.ε) :=
    mul_le_mul m (by linarith only [a]) (by positivity) (factor_pos _).le
  have z := mul_le_mul_of_nonneg_left b (show 0 ≤ (A.card:ℝ)*B.card by positivity)
  have k : 0 ≤ factor r * S.ε := mul_nonneg (factor_pos _).le q.le
  have c := (rent_le u S T).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast x : (2:ℝ)^(space r S T) ≤ A.card) k)
  have d := (rent_le u S T).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast y : (2:ℝ)^(space r S T) ≤ B.card) k)
  unfold fee error
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) B.card),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) A.card)]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end
