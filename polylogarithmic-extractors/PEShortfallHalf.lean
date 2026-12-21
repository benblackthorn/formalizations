module

public import PEShortfallTest

public section
noncomputable section

/-! # Support tests on a uniform product -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Finset Urn

variable {n u k l m : ℕ} {D E L B R : Type}
variable [Fintype D] [Fintype E] [Fintype L] [Fintype B] [Fintype R]

omit [Fintype L] [Fintype R] in
/-- At the extra bit the support test costs at most half on each fiber.
    A single repeated value, or a longer output, makes this strict. -/
theorem missing (p : L ↪ R) (f : L → B → Word m)
    (r : 2 * Fintype.card B ≤ 2^m)
    (bad : ∃ i, 2 * Fintype.card B < 2^m ∨ ¬ Function.Injective (f i)) :
    ∃ T : R → Word m → ℝ, (∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) ∧
      (∀ i j, T (p i) (f i j) = 1) ∧ (∀ i, avg (T (p i)) ≤ 1/2) ∧
      ∃ i, avg (T (p i)) < 1/2 := by
  let S (i : L) := univ.image (f i)
  let U := Function.extend p S (fun _ => ∅)
  let T (a : R) (z : Word m) : ℝ := if z ∈ U a then 1 else 0
  have h (i : L) : U (p i) = S i := p.injective.extend_apply _ _ _
  have e (i : L) : avg (T (p i)) = ((S i).card:ℝ) / 2^m := by
    simp [avg,T,h]
  have g (i : L) : (S i).card ≤ Fintype.card B := card_image_le.trans_eq (card_univ)
  refine ⟨T,fun _ _ => by unfold T; split <;> simp,?_,?_,?_⟩
  · intro i j
    exact ite_eq_left (by rw [h];exact mem_image_of_mem _ (mem_univ _))
  · intro i
    rw [e,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left _ (g i)).trans r
  obtain ⟨i,hb⟩ := bad
  refine ⟨i,?_⟩
  rw [e,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  suffices h' : 2*(S i).card < 2^m by exact_mod_cast h'
  rcases hb with w|w
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (g i)) w
  have b : (S i).card ≠ Fintype.card B := by
    intro b
    have d := card_image_iff.mp (show (univ.image (f i)).card = univ.card by
      rw [card_univ]; exact b)
    exact w fun _ _ eq => d (mem_univ _) (mem_univ _) eq
  have := g i
  omega

theorem exceeds (x : D ↪ Word n) (y : E ↪ Word n)
    (g : Word n → Word n → R) (F : Word n → Word n → Word m)
    (T : R → Word m → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1)
    (a : ∀ i j, T (g (x i) (y j)) (F (x i) (y j)) = 1)
    (v : ∀ i j, avg (T (g (x i) (y j))) ≤ 1/2)
    (w : ∃ i j, avg (T (g (x i) (y j))) < 1/2) :
    1/2 < distance (law x) (law y) (fun _ _ => 1) g F := by
  obtain ⟨i,j,l⟩ := w
  apply lt_of_lt_of_le _ (TV.bounded h)
  let f (a b : Word n) := T (g a b) (F a b) - avg (T (g a b))
  have z : TV.score (law x) (law y) (fun _ _ => 1) g F T =
      (∑ b : D × E, f (x b.1) (y b.2)) / Fintype.card (D × E) := by
    simp only [TV.score,mul_one,mul_assoc,← mul_sum,Fintype.sum_prod_type]
    rw [law_sum]
    simp_rw [law_sum]
    rw [← sum_div,div_div,Fintype.card_prod,Nat.cast_mul,mul_comm]
  rw [z,lt_div_iff₀ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(i,j)⟩),mul_comm,
    ← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_lt_sum (fun b _ => ?_) ⟨(i,j),mem_univ _,?_⟩
  · unfold f
    rw [a]
    linarith [v b.1 b.2]
  · change 1/2 < f (x i) (y j)
    unfold f
    rw [a]
    linarith

end Boundary
end PolylogExtractors

end

/-! ## Placing two points in one observation class -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Urn

variable {k n l m u : ℕ}

private theorem pins {D E X : Type} [Fintype D] [Fintype E] [Fintype X]
    (tag : D → E) (i : Function.Injective tag)
    (a : 1 < Fintype.card D) (h : Fintype.card E ≤ Fintype.card X)
    (x y : X) : ∃ (f : E ↪ X) (j k : D), f (tag j) = x ∧ f (tag k) = y := by
  obtain ⟨j,k,r⟩ := Fintype.one_lt_card_iff.mp a
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le h
  let g := b.trans (Equiv.swap (b (tag j)) x).toEmbedding
  have gj : g (tag j) = x := Equiv.swap_apply_left _ _
  by_cases e : x = y
  · exact ⟨g,j,j,gj,gj.trans e⟩
  let p := Equiv.swap (g (tag k)) y
  refine ⟨g.trans p.toEmbedding,j,k,?_,Equiv.swap_apply_left _ _⟩
  change p (g (tag j)) = x
  exact (Equiv.swap_apply_of_ne_of_ne ((g.injective.comp i).ne r)
    (ne_of_eq_of_ne gj e)).trans gj

theorem count (a : u ≤ k) :
    Fintype.card (Word u × Word (k-u)) = 2^k := by
  rw [Fintype.card_prod,TV.card,TV.card,← pow_add,Nat.add_sub_of_le a]

private theorem many (a : 0 < k) : 1 < Fintype.card (Word k) := by
  rw [TV.card]
  exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) a.ne'

theorem first (a : u < k) (b : k ≤ n) (p q : Word n) :
    ∃ (x : Word u × Word (k-u) ↪ Word n) (j j' : Word (k-u)),
      x (0,j) = p ∧ x (0,j') = q := by
  apply pins (fun j => (0,j)) (fun _ _ e => congrArg Prod.snd e) (many (by omega))
  rw [count a.le,TV.card]
  exact Nat.pow_le_pow_right (by decide) b

theorem other (a : 0 < l) (b : l ≤ n) (p q : Word n) :
    ∃ (y : Word l ↪ Word n) (j j' : Word l), y j = p ∧ y j' = q := by
  apply pins id Function.injective_id (many a)
  rw [TV.card,TV.card]
  exact Nat.pow_le_pow_right (by decide) b

/-- Return the class index on the chosen support and zero off it. -/
@[expose] def report (x : Word u × Word k ↪ Word n) : Word n → Word u :=
  Function.extend x Prod.fst (fun _ => 0)

theorem tag (x : Word u × Word k ↪ Word n) (j : Word u × Word k) :
    report x (x j) = j.1 := x.injective.extend_apply _ _ _

theorem inputs (p : Context) (a : p.u < p.k₁)
    (x : Word p.u × Word (p.k₁-p.u) ↪ Word p.n) (y : Word p.k₂ ↪ Word p.n) :
    p.instanceLaw (law x) (law y) (fun b _ => report x b) ∧
      Separate (fun (b _ : Word p.n) => report x b) ∧
      Allowed (fun (b _ : Word p.n) => report x b) 0 := by
  refine ⟨⟨source _ (count a.le),source _ (TV.card _),fun i => ?_⟩,
    Or.inl ⟨report x,fun _ _ => rfl⟩,row_rank⟩
  exact (row_rank (A := report x) (Y := Word p.n) i).mono (Nat.zero_le _)

end Boundary
end PolylogExtractors

end

/-! ## A repeated entry in a disclosed column -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Urn

variable {m : ℕ}

/-- The support test uses the disclosed column and a report on the first word. -/
theorem badColumnGiven (p : Context) (v : p.k₁ ≤ p.n) (w : p.k₂ ≤ p.n)
    (e : p.u < p.k₁) (q : 0 < p.k₂) (z : p.k₁+1 ≤ m+p.u)
    (F : Word p.n → Word p.n → Word m)
    (bad : p.k₁+1 < m+p.u ∨ ¬ ∀ t, Function.Injective (fun s => F s t)) :
    ∃ μ ν, ∃ f : Word p.n → Word p.u, p.instanceLaw μ ν (fun x _ => f x) ∧
      Allowed (fun (x _ : Word p.n) => f x) 0 ∧
      1/2 < distance μ ν (fun _ _ => 1) (fun x y => (y,f x)) F := by
  obtain ⟨s,s',t,h,g⟩ :
      ∃ s s' t, F s t = F s' t ∧ (p.k₁+1 < m+p.u ∨ s ≠ s') := by
    rcases bad with b | b
    · exact ⟨0,0,0,rfl,.inl b⟩
    simp only [Function.Injective] at b
    push Not at b
    obtain ⟨t,a,b,h,r⟩ := b
    exact ⟨a,b,t,h,.inr r⟩
  obtain ⟨x,i,i',r,r'⟩ := first e v s s'
  obtain ⟨y,j,_,l,_⟩ := other q w t t
  let f (a : Word p.k₂ × Word p.u) (b : Word (p.k₁-p.u)) := F (x (a.2,b)) (y a.1)
  have N : 2 * Fintype.card (Word (p.k₁-p.u)) = 2 ^ (p.k₁-p.u+1) := by
    rw [TV.card,pow_succ']
  have h₁ : 2 * Fintype.card (Word (p.k₁-p.u)) ≤ 2^m := by
    rw [N]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2 * Fintype.card (Word (p.k₁-p.u)) < 2^m ∨ ¬ Function.Injective (f (j,0)) := by
    rcases g with a|a
    · rw [N]
      exact Or.inl (Nat.pow_lt_pow_right (by decide) (by omega))
    refine Or.inr fun inj => a ?_
    have d : i = i' := inj (by simp only [f,r,r',l]; exact h)
    rw [← r,← r',d]
  let π := y.prodMap (Function.Embedding.refl (Word p.u))
  obtain ⟨T,t₀,h₃,h₄,a,h₅⟩ := missing π f h₁ ⟨(j,0),h₂⟩
  obtain ⟨α,_,γ⟩ := inputs p e x y
  refine ⟨_,_,report x,α,γ,?_⟩
  apply exceeds x y _ _ T t₀
  · intro b c
    simp only [tag]
    exact h₃ (c,b.1) b.2
  · intro b c
    simp only [tag]
    exact h₄ (c,b.1)
  · refine ⟨(a.2,0),a.1,?_⟩
    simp only [tag]
    exact h₅

theorem badColumn (p : Context) (v : p.k₁ ≤ p.n) (w : p.k₂ ≤ p.n)
    (e : p.u < p.k₁) (q : 0 < p.k₂) (z : p.k₁+1 ≤ m+p.u)
    (F : Word p.n → Word p.n → Word m)
    (bad : p.k₁+1 < m+p.u ∨ ¬ ∀ t, Function.Injective (fun s => F s t)) :
    ∃ μ ν A, p.instanceLaw μ ν A ∧ Separate A ∧ Allowed A 0 ∧
      1/2 < error .sum μ ν A F := by
  obtain ⟨μ,ν,f,h,r,d⟩ := badColumnGiven p v w e q z F bad
  exact ⟨μ,ν,fun x _ => f x,h,Or.inl ⟨f,fun _ _ => rfl⟩,r,d.trans_le (le_max_right _ _)⟩

end Boundary
end PolylogExtractors

end

/-! ## A support test with an optional strict witness -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn Boundary

variable {n m : ℕ} {D E L B R : Type} [Fintype D] [Fintype E] [Fintype L] [Fintype B] [Fintype R]

omit [Fintype L] [Fintype R] in
theorem occupied (p : L ↪ R) (f : L → B → Word m)
    (r : 2 * Fintype.card B ≤ 2^m) :
    ∃ T : R → Word m → ℝ, (∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) ∧
      (∀ i j, T (p i) (f i j) = 1) ∧ ∀ i, avg (T (p i)) ≤ 1/2 := by
  let S (i : L) := univ.image (f i)
  let T (a : R) (z : Word m) : ℝ := if z ∈ Function.extend p S (fun _ => ∅) a then 1 else 0
  have h (i : L) : Function.extend p S (fun _ => ∅) (p i) = S i := p.injective.extend_apply _ _ _
  refine ⟨T,fun _ _ => by unfold T; split <;> simp,?_,?_⟩
  · intro i j
    exact ite_eq_left (by rw [h]; exact mem_image_of_mem _ (mem_univ _))
  intro i
  have e : avg (T (p i)) = ((S i).card:ℝ) / 2^m := by simp [avg,T,h]
  rw [e,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left _ (show (S i).card ≤ Fintype.card B from
    card_image_le.trans_eq card_univ)).trans r

theorem at_least [Nonempty D] [Nonempty E] (x : D ↪ Word n) (y : E ↪ Word n)
    (g : Word n → Word n → R) (F : Word n → Word n → Word m)
    (T : R → Word m → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1)
    (a : ∀ i j, T (g (x i) (y j)) (F (x i) (y j)) = 1)
    (v : ∀ i j, avg (T (g (x i) (y j))) ≤ 1/2) :
    1/2 ≤ distance (law x) (law y) (fun _ _ => 1) g F := by
  apply le_trans _ (TV.bounded h)
  let f (a b : Word n) := T (g a b) (F a b) - avg (T (g a b))
  have z : TV.score (law x) (law y) (fun _ _ => 1) g F T =
      avg (fun b : D × E => f (x b.1) (y b.2)) := by
    simp only [TV.score,mul_one,mul_assoc,← mul_sum,Fintype.sum_prod_type,avg]
    rw [law_sum]
    simp_rw [law_sum]
    rw [← sum_div,div_div,Fintype.card_prod,Nat.cast_mul,mul_comm]
    rfl
  rw [z]
  exact Avg.ge fun b => by unfold f; rw [a]; linarith only [v b.1 b.2]

omit [Fintype L] in
theorem by_support [Nonempty D] [Nonempty E] {ε : ℝ} (x : D ↪ Word n) (y : E ↪ Word n)
    (g : Word n → Word n → R) (F : Word n → Word n → Word m)
    (p : L ↪ R) (f : L → B → Word m) (r : 2 * Fintype.card B ≤ 2^m)
    (col : ∀ i j, ∃ w k, g (x i) (y j) = p w ∧ F (x i) (y j) = f w k)
    (onto : ∀ w, ∃ i j, g (x i) (y j) = p w) (lo : ε ≤ 1/2)
    (bad : ε = 1/2 → ∃ i, 2 * Fintype.card B < 2^m ∨ ¬ Function.Injective (f i)) :
    ε < distance (law x) (law y) (fun _ _ => 1) g F := by
  have transfer (T : R → Word m → ℝ) (u : ∀ i j, T (p i) (f i j) = 1)
      (v : ∀ i, avg (T (p i)) ≤ 1/2) :
      (∀ i j, T (g (x i) (y j)) (F (x i) (y j)) = 1) ∧
      ∀ i j, avg (T (g (x i) (y j))) ≤ 1/2 := by
    constructor <;> intro i j <;> obtain ⟨w,k,a,b⟩ := col i j
    · rw [a,b,u]
    rw [a]; exact v w
  rcases lo.eq_or_lt with h|h
  · obtain ⟨T,t,u,v,i,b⟩ := missing p f r (bad h)
    obtain ⟨j,k,e⟩ := onto i
    exact h.trans_lt (exceeds x y g F T t (transfer T u v).1 (transfer T u v).2
      ⟨j,k,e.symm ▸ b⟩)
  obtain ⟨T,t,u,v⟩ := occupied p f r
  exact h.trans_le (at_least x y g F T t (transfer T u v).1 (transfer T u v).2)

end PolylogExtractors.Shortfall

end

/-! ## The support obstruction with each relevant disclosure -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn Boundary
variable {p : Context} {m : ℕ} {ε : ℝ}

theorem too_large_pair (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (u : p.u < p.k₁) (v : 0 < p.k₂) (z : p.k₁+p.k₂+1 ≤ m+p.u)
    (lo : ε ≤ 1/2) (bad : ε = 1/2 → p.k₁+p.k₂+1 < m+p.u ∨ m < p.n+p.n)
    (F : Word p.n → Word p.n → Word m) : attack p .pair ε F := by
  obtain ⟨s,t,s',t',h,g⟩ :
      ∃ s t s' t', F s t = F s' t' ∧
        (ε = 1/2 → p.k₁+p.k₂+1 < m+p.u ∨ (s,t) ≠ (s',t')) := by
    by_cases e : m < p.n+p.n
    · have r : ¬ Function.Injective (Function.uncurry F) := by
        intro w
        have k := Fintype.card_le_of_injective _ w
        rw [Fintype.card_prod,TV.card,TV.card,← pow_add] at k
        exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) e).not_ge k
      unfold Function.Injective at r
      push Not at r
      obtain ⟨x,y,e,n⟩ := r
      exact ⟨x.1,x.2,y.1,y.2,e,fun _ => .inr n⟩
    exact ⟨0,0,0,0,rfl,fun w => .inl ((bad w).resolve_right e)⟩
  obtain ⟨x,i,i',r,r'⟩ := first u a s s'
  obtain ⟨y,j,j',l,l'⟩ := Boundary.other v b t t'
  let f (a : Word p.u) (b : Word (p.k₁-p.u) × Word p.k₂) := F (x (a,b.1)) (y b.2)
  have N : 2 * Fintype.card (Word (p.k₁-p.u) × Word p.k₂) =
      2 ^ (p.k₁-p.u+p.k₂+1) := by rw [Fintype.card_prod,TV.card,TV.card,← pow_add,pow_succ']
  obtain ⟨α,_,_⟩ := inputs p u x y
  refine ⟨law x,law y,Boundary.report x,α.1,α.2.1,seen _ _,?_⟩
  apply by_support x y (fun a _ => Boundary.report x a) F (Function.Embedding.refl _) f
    (by rw [N]; exact Nat.pow_le_pow_right (by decide) (by omega)) _ _ lo
  · intro e
    refine ⟨0,?_⟩
    rcases g e with gt|ne
    · rw [N]
      exact .inl (Nat.pow_lt_pow_right (by decide) (by omega))
    refine .inr fun inj => ne ?_
    have d : (i,j) = (i',j') := inj (by simp only [f,r,r',l,l']; exact h)
    exact (show (s,t) = (x (0,i),y j) by rw [r,l]).trans
      ((congrArg (fun z => (x (0,z.1), y z.2)) d).trans (by simp only [r',l']))
  · exact fun d k => ⟨d.1,(d.2,k),Boundary.tag x d,rfl⟩
  exact fun w => ⟨(w,0),0,Boundary.tag x _⟩

theorem too_large_sum (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (u : p.u < p.k₁) (v : 0 < p.k₂) (z : p.k₁+1 ≤ m+p.u)
    (lo : ε ≤ 1/2) (bad : ε = 1/2 → p.k₁+1 < m+p.u ∨ m < p.n)
    (F : Word p.n → Word p.n → Word m) : attack p .sum ε F := by
  rcases lo.eq_or_lt with h|h
  · have d : p.k₁+1 < m+p.u ∨ ¬ ∀ y, Function.Injective (fun x => F x y) := by
      rcases bad h with w|w
      · exact .inl w
      refine .inr fun inj => ?_
      have t := Fintype.card_le_of_injective _ (inj 0)
      rw [TV.card,TV.card] at t
      exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) w).not_ge t
    obtain ⟨μ,ν,f,s,_,l⟩ := badColumnGiven p a b u v z F d
    exact ⟨μ,ν,f,s.1,s.2.1,seen _ _,h.trans_lt l⟩
  obtain ⟨x,_⟩ := first u a 0 0
  obtain ⟨y,_⟩ := Boundary.other v b 0 0
  let f (a : Word p.k₂ × Word p.u) (i : Word (p.k₁-p.u)) := F (x (a.2,i)) (y a.1)
  obtain ⟨α,_,_⟩ := inputs p u x y
  refine ⟨law x,law y,Boundary.report x,α.1,α.2.1,seen _ _,?_⟩
  apply by_support x y (fun a b => (b,Boundary.report x a)) F (y.prodMap (.refl _)) f
    (by rw [TV.card,← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)) _ _ lo
  · exact fun w => (h.ne w).elim
  · exact fun d k => ⟨(k,d.1),d.2,Prod.ext rfl (Boundary.tag x d),rfl⟩
  exact fun w => ⟨(w.2,0),w.1,Prod.ext rfl (Boundary.tag x _)⟩

end PolylogExtractors.Shortfall

end
