module

public import PEHonestMean

public section
noncomputable section

/-! # Both centered inequalities for the original joint seed -/

section

open Classical Finset

namespace PolylogExtractors.Expanded.Experiment
open JointChanges.Plan
variable {q : Experiment}

theorem centered : SignedMoments := by
  intro q h Q b
  refine ⟨h.good.mean_weight Q (fun r s => ?_),?_⟩
  · rw [abs_of_nonneg (b r s).1]
    exact (b r s).2
  have h₂ (r s) : 0 ≤ Q r s/2 ∧ Q r s/2 ≤ 1 := by
    obtain ⟨a,c⟩ := b r s
    constructor <;> linarith
  have hg := h.good.second (fun r s => Q r s/2) h₂
  have he (r s) (v : ℝ) : Q r s/2 * v = (1/2)*(Q r s*v) := by ring
  simp only [he,Avg.cmul] at hg
  linarith only [hg]

end PolylogExtractors.Expanded.Experiment

end

/-! ## An arbitrary Boolean event in a rectangular transcript -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}

theorem rank {A : Word n → Word n → Word u} (h : Fibres A) (P : Word u → Prop) :
    (Matrix.of fun x y => (sign (P (A x y)) : ℂ)).rank ≤ 2^u := by
  choose S T e using h
  let M (i : Word u) : WalshRank.CM n :=
    Matrix.vecMulVec (fun x => if x ∈ S i then (sign (P i) : ℂ) else 0)
      (fun y => if y ∈ T i then 1 else 0)
  have hm : (Matrix.of fun x y => (sign (P (A x y)) : ℂ)) = ∑ i, M i := by
    ext x y
    rw [Matrix.sum_apply,Finset.sum_eq_single (A x y)]
    · obtain ⟨hx,hy⟩ := (e _ x y).mp rfl
      simp [M,Matrix.vecMulVec,hx,hy]
    · intro i _ hi
      have t := mt (e i x y).mpr (Ne.symm hi)
      by_cases hx : x ∈ S i
      · have hy : y ∉ T i := fun hy => t ⟨hx,hy⟩
        simp [M,Matrix.vecMulVec,hy]
      simp [M,Matrix.vecMulVec,hx]
    simp
  rw [hm]
  apply (WalshRank.rank_sum_le _ _).trans
  exact (sum_le_sum (s := univ) (f:=fun i => (M i).rank) (g:=fun _ => 1)
    (fun _ _ => Matrix.rank_vecMulVec_le _ _)).trans_eq (by simp [Word])

theorem protocol {A : Word n → Word n → Word u} (h : Fibres A) (B : Word u → Word u) :
    Observed (fun x y => B (A x y)) 0 := by
  intro i
  refine ⟨?_,Unit,inferInstance,fun _ => 1,
    fun _ => Matrix.of fun x y => (sign (B (A x y) = i) : ℂ),fun _ => zero_le_one,
    by simp,fun _ => ?_,?_⟩
  · intro x y
    by_cases e : B (A x y) = i <;> simp [sign,e]
  · exact (rank h (fun w => B w = i)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  intro x y
  simp

end PolylogExtractors.Question

end

/-! ## A repeated pair costs the last bit -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Urn

variable {m : ℕ}

theorem badPair (p : Context) (v : p.k₁ ≤ p.n) (w : p.k₂ ≤ p.n)
    (e : p.u < p.k₁) (q : 0 < p.k₂) (z : p.k₁+p.k₂+1 ≤ m+p.u)
    (F : Word p.n → Word p.n → Word m)
    (bad : p.k₁+p.k₂+1 < m+p.u ∨ ¬ Function.Injective (Function.uncurry F)) :
    ∃ μ ν A, p.instanceLaw μ ν A ∧ Separate A ∧ Allowed A 0 ∧
      1/2 < error .pair μ ν A F := by
  obtain ⟨s,t,s',t',h,g⟩ :
      ∃ s t s' t', F s t = F s' t' ∧ (p.k₁+p.k₂+1 < m+p.u ∨ (s,t) ≠ (s',t')) := by
    rcases bad with b | b
    · exact ⟨0,0,0,0,rfl,.inl b⟩
    rw [Function.Injective] at b
    push Not at b
    obtain ⟨a,b,h,r⟩ := b
    exact ⟨a.1,a.2,b.1,b.2,h,.inr r⟩
  obtain ⟨x,i,i',r,r'⟩ := first e v s s'
  obtain ⟨y,j,j',l,l'⟩ := other q w t t'
  let f (a : Word p.u) (b : Word (p.k₁-p.u) × Word p.k₂) :=
    F (x (a,b.1)) (y b.2)
  have N : 2 * Fintype.card (Word (p.k₁-p.u) × Word p.k₂) =
      2 ^ (p.k₁-p.u+p.k₂+1) := by rw [Fintype.card_prod,TV.card,TV.card,← pow_add,pow_succ']
  have h₁ : 2 * Fintype.card (Word (p.k₁-p.u) × Word p.k₂) ≤ 2^m := by
    rw [N]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2 * Fintype.card (Word (p.k₁-p.u) × Word p.k₂) < 2^m ∨
      ¬ Function.Injective (f 0) := by
    rcases g with a|a
    · rw [N]
      exact Or.inl (Nat.pow_lt_pow_right (by decide) (by omega))
    refine Or.inr fun inj => a ?_
    have d : (i,j) = (i',j') := inj (by simp only [f,r,r',l,l']; exact h)
    exact (show (s,t) = (x (0,i),y j) by rw [r,l]).trans
      ((congrArg (fun z => (x (0,z.1), y z.2)) d).trans (by simp only [r',l']))
  obtain ⟨T,t₀,h₃,h₄,a,h₅⟩ := missing (Function.Embedding.refl _) f h₁ ⟨0,h₂⟩
  obtain ⟨α,β,γ⟩ := inputs p e x y
  refine ⟨_,_,_,α,β,γ,exceeds x y _ _ T t₀ ?_ ?_ ?_⟩
  · intro b j
    rw [tag]
    exact h₃ b.1 (b.2,j)
  · intro b j
    rw [tag]
    exact h₄ b.1
  · refine ⟨(a,0),0,?_⟩
    rw [tag]
    exact h₅

end Boundary
end PolylogExtractors

end

/-! ## Recovery from the output and either disclosure -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

variable {mode : Mode} {p : Context} {m : ℕ} {F : Word p.n → Word p.n → Word m}

theorem size {n : ℕ} {G : Word n → Word n → Word m} (r : Reveals mode G) :
    capacity n mode ≤ m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  cases mode with
  | false =>
    have a := Fintype.card_le_of_injective _ (show Function.Injective
      (Function.uncurry G) from r)
    simpa only [Fintype.card_prod, TV.card, capacity, Disclosure.ambient, Bool.cond_false,
      pow_add] using a
  | true =>
    simp only [Reveals] at r
    simpa only [capacity, Disclosure.ambient, Bool.cond_true, TV.card] using
      Fintype.card_le_of_injective _ (r.1 0)

theorem sufficient (a : p.halfDomain mode) (v : m+p.u = p.available mode + 1)
    (r : Reveals mode F) {μ ν : Word p.n → ℝ} (b : Source μ p.k₁) (c : Source ν p.k₂)
    (A : Word p.n → Word p.n → Word p.u) : error mode μ ν A F ≤ 1/2 := by
  cases mode with
  | false => exact Maximum.Endpoints.pair b c A r (.inl ⟨v, le_rfl⟩)
  | true =>
    simp only [Reveals] at r
    refine max_le (Maximum.Endpoints.rows b c A r.1 (.inl ⟨?_, le_rfl⟩)) ?_
    · rw [← a.2.2.1 rfl]
      exact v
    · rw [TV.flip]
      exact Maximum.Endpoints.rows c b (fun y x => A x y) r.2 (.inl ⟨v, le_rfl⟩)

theorem necessary (a : p.halfDomain mode) (v : p.available mode < m+p.u)
    (b : ¬ (m+p.u = p.available mode + 1 ∧ Reveals mode F)) :
    ∃ μ ν A, p.instanceLaw μ ν A ∧ Separate A ∧ Allowed A 0 ∧
      1/2 < error mode μ ν A F := by
  obtain ⟨k,l,j,s⟩ := a
  obtain ⟨u,t⟩ := lt_min_iff.mp s
  have d := lt_of_le_of_lt (Nat.zero_le _) t
  cases mode with
  | false =>
    apply badPair p k l u d v F
    exact or_iff_not_imp_left.mpr fun h g => b ⟨(le_antisymm v (le_of_not_gt h)).symm,g⟩
  | true =>
    have e := j rfl
    rcases (show p.k₁+1 ≤ m+p.u from v).eq_or_lt with o|o
    · by_cases g : ∀ y, Function.Injective (fun x => F x y)
      case neg => exact badColumn p k l u d v F (.inr g)
      have bad : ¬ ∀ x, Function.Injective (F x) :=
        fun h => b ⟨o.symm,h,g⟩
      obtain ⟨ν,μ,A,⟨x,y,_⟩,z,r,H⟩ :=
        badColumn p k l u d v (fun y x => F x y) (.inr bad)
      have r' : Allowed (fun x y => A y x) 0 := fun q => (r q).flip
      refine ⟨μ,ν,fun x y => A y x,⟨e ▸ y,e ▸ x,fun q => (r' q).mono (Nat.zero_le _)⟩,
        ?_,r',?_⟩
      · rcases z with ⟨f,f'⟩ | ⟨f,f'⟩
        · exact Or.inr ⟨f,fun _ _ => f' _ _⟩
        · exact Or.inl ⟨f,fun _ _ => f' _ _⟩
      · simp only [error, Mode.sum, Bool.cond_true] at H ⊢
        rw [TV.flip ν μ,TV.flip ν μ,max_comm] at H
        exact H
    exact badColumn p k l u d v F (.inl o)

end Boundary
end PolylogExtractors

end

/-! ## The copying program at arbitrary entropy thresholds -/

section

open Classical Finset

namespace PolylogExtractors.Recovery
variable {n m : ℕ} {mode : Mode}

/-- Natural number encoded by the pair, or by the first register containing the sum. -/
@[expose] def encode : Mode → Word n × Word n → ℕ
  | .pair, z => number z.1 + 2^n * number z.2
  | .sum, z => number z.1

private theorem fits (h : capacity n mode ≤ m) (z : Word n × Word n) :
    number (Place.word m (encode mode z)) = encode mode z := by
  rw [Place.number_word,Nat.mod_eq_of_lt]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
  cases mode with
  | true => exact Place.number_bound _
  | false =>
    change number z.1 + 2^n * number z.2 < 2^(n+n)
    have a := Place.number_bound z.1
    have b := Nat.mul_le_mul_left (2^n) (Place.number_bound z.2)
    rw [Nat.mul_succ] at b
    rw [pow_add]
    omega

private theorem pair_inj {x y : Word n × Word n} (e : encode .pair x = encode .pair y) :
    x = y := by
  simp only [encode] at e
  have f := congrArg (· % 2^n) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Place.number_bound _)] at f
  refine Prod.ext (Place.inj f) (Place.inj ?_)
  rw [f] at e
  exact Nat.mul_left_cancel (by positivity : 0 < 2^n) (Nat.add_left_cancel e)

private theorem recovers (h : capacity n mode ≤ m) :
    Reveals mode (fun x y : Word n => Place.word m (encode mode (read mode x y))) := by
  have recover : ∀ a b : Word n × Word n,
      Place.word m (encode mode a) = Place.word m (encode mode b) →
        encode mode a = encode mode b := by
    intro a b e
    simpa only [fits h] using congrArg number e
  cases mode with
  | false => exact fun _ _ e => pair_inj (recover _ _ e)
  | true =>
    constructor
    · intro x _ _ e
      exact add_left_cancel (Place.inj (recover _ _ e))
    · intro y _ _ e
      exact add_right_cancel (Place.inj (recover _ _ e))

theorem copy (mode : Mode) : Copy mode := by
  let N (i : Feasible mode) := i.val.n
  let M (i : Feasible mode) := i.val.available mode + 1 - i.val.u
  let L (w : Calls N) := N w.1
  let v (w : Calls N) := registers [L w,w.1.val.k₁,w.1.val.k₂,w.1.val.u,
    number w.2.1,number w.2.2]
  have b : Bounded L L := ⟨1,fun _ => by rw [pow_one]; omega⟩
  have r : Program L v L := by
    refine Program.load (v := v) (.const 0) ?_
    change Fits L L
    exact ⟨1,fun w => by
      rw [pow_one]
      exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have a : Program L v (fun w => number w.2.1) :=
    .load (v := v) (.const 4) (b.word fun w => w.2.1)
  have c : Program L v (fun w => number w.2.2) :=
    .load (v := v) (.const 5) (b.word fun w => w.2.2)
  refine ⟨fun i z => Place.word (M i) (encode mode z),fun i => recovers i.property.2,?_⟩
  change Program L v (fun w => number (Place.word (M w.1) (encode mode w.2)))
  have eq : ∀ w : Calls N, number (Place.word (M w.1) (encode mode w.2)) =
      encode mode w.2 := fun w => fits w.1.property.2 _
  simp_rw [eq]
  have go : ∀ s, Program L v (fun w => encode s w.2) := by
    rintro (_|_)
    · exact a.add ((r.shift b).mul c)
    · exact a
  exact go mode

end PolylogExtractors.Recovery

end

/-! ## A missed fiber in either disclosure direction is witnessed by a single source -/

section

open Classical Finset

namespace PolylogExtractors.Recovery
open Boundary
variable {m : Mode} {p : Context} {l : ℕ} {F : Word p.n → Word p.n → Word l}

theorem observed {A : Word p.n → Word p.n → Word p.u} (h : Separate A) :
    Observed A 0 := by
  refine Question.protocol (A:=A) ?_ id
  intro i
  rcases h with ⟨f,h⟩|⟨f,h⟩
  · exact ⟨{x | f x = i},Set.univ,fun x y => by simp [h]⟩
  exact ⟨Set.univ,{y | f y = i},fun x y => by simp [h]⟩

theorem missed (h : Range p) (g : p.available m < l+p.u)
    (b : ¬ (l+p.u = p.available m + 1 ∧ recover p m F)) :
    ∃ μ ν A, Source μ p.k₁ ∧ Source ν p.k₂ ∧ Separate A ∧ Observed A 0 ∧
      1/2 < loss p m μ ν A F := by
  by_cases e : m = .sum ∧ p.k₁ ≠ p.k₂
  · obtain ⟨rfl,t⟩ := e
    simp only [Context.available,cond,recover,t,ne_eq,not_false_eq_true,and_self,↓reduceIte] at g b
    have hu := lt_min_iff.mp h.2.2
    obtain ⟨μ,ν,f,hg,_,he⟩ := badColumnGiven p h.1 h.2.1 hu.1
      (lt_of_le_of_lt (Nat.zero_le _) hu.2) g F
      (or_iff_not_imp_left.mpr fun k r => b ⟨by omega,r⟩)
    have s : Separate (fun x (_ : Word p.n) => f x) := Or.inl ⟨f,fun _ _ => rfl⟩
    exact ⟨μ,ν,_,hg.1,hg.2.1,s,observed s,by simpa [loss,t] using he⟩
  have h₀ : p.halfDomain m :=
    ⟨h.1,h.2.1,fun k => Classical.byContradiction fun t => e ⟨k,t⟩,h.2.2⟩
  rw [recover,ite_eq_right e] at b
  obtain ⟨μ,ν,A,hg,s,_,he⟩ := Boundary.necessary h₀ g b
  exact ⟨μ,ν,A,hg.1,hg.2.1,s,observed s,by simpa only [loss,e,↓reduceIte] using he⟩

end PolylogExtractors.Recovery

end

/-! ## Exact recovery at half error for arbitrary admissible source sizes -/

section

open Classical Finset

namespace PolylogExtractors.Recovery
open Boundary
variable {m : Mode} {p : Context} {l : ℕ} {F : Word p.n → Word p.n → Word l}

theorem enough (h : Range p) (w : l+p.u = p.available m + 1) (r : recover p m F) :
    capacity p.n m ≤ l ∧ ∀ μ ν, Source μ p.k₁ → Source ν p.k₂ →
      ∀ A : Word p.n → Word p.n → Word p.u, loss p m μ ν A F ≤ 1/2 := by
  by_cases e : m = .sum ∧ p.k₁ ≠ p.k₂
  · rw [recover,ite_eq_left e] at r
    obtain ⟨rfl,t⟩ := e
    constructor
    · apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      simpa only [capacity, Disclosure.ambient, Mode.sum, Bool.cond_true, TV.card] using
        Fintype.card_le_of_injective _ (r 0)
    intro μ ν x y A
    simp only [loss,t,ne_eq,not_false_eq_true,and_self,↓reduceIte]
    rw [TV.flip]
    exact Maximum.Endpoints.rows y x (fun y x => A x y) r (.inl ⟨w, le_rfl⟩)
  rw [recover,ite_eq_right e] at r
  have h₀ : p.halfDomain m :=
    ⟨h.1,h.2.1,fun k => Classical.byContradiction fun t => e ⟨k,t⟩,h.2.2⟩
  refine ⟨Boundary.size r,?_⟩
  intro μ ν x y A
  rw [loss,ite_eq_right e]
  exact Boundary.sufficient h₀ w r x y A

theorem criterion : Criterion := by
  intro m
  refine ⟨copy m,?_⟩
  intro p l F h g
  exact ⟨fun j => enough h j.1 j.2,missed h g⟩

end PolylogExtractors.Recovery

end
