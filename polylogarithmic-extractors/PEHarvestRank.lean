module

public import PEHarvestViews
import WBoost
import WGAffine
import WGLeaves

public section
noncomputable section

/-! # The common log-sixth-power threshold for both cuts -/

section

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

variable {A C n k l s U : ℕ}

theorem ones (n : ℕ) : 1 ≤ scale n ∧ scale n ≤ scale n ^ 2 ∧ scale n ^ 2 ≤ scale n ^ 6 :=
  ⟨by unfold scale;omega,Nat.le_self_pow (by decide) _,
    Nat.pow_le_pow_right (by unfold scale;omega) (by decide)⟩

theorem logarithmic (A : ℕ) (hc : 1 ≤ C) (hn : 2 ≤ n)
    (a : cost C n ≤ k) (b : cost C n ≤ l) (e : k+l ≤ n) :
    Admit A C (view n k l (bits n)) := by
  have ⟨hb,ht⟩ := bits_bounds hn
  have ⟨hs,v,_⟩ := ones n
  have u : 1 ≤ cost C n := Nat.mul_pos (Nat.mul_pos (by decide) hc) (Nat.pow_pos hs)
  refine ⟨by exact (show 1 ≤ n by omega),by exact (show 1 ≤ bits n by omega),rfl,rfl,e,
    u.trans (le_min a b),.inl ?_⟩
  change C*(scale n+bits n)*(0+scale n^2)^2 ≤ min k l
  refine le_trans ?_ (le_min a b)
  rw [zero_add]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
    (show scale n + bits n ≤ 2*scale n^2 by omega))).trans_eq ?_
  unfold cost
  ring

theorem branch_window (A : ℕ) (hc : 1 ≤ C) :
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
      Admit A C (view n (cost C n) (cost C n) (bits n)) ∧
        (2:ℕ)^(n-2*cost C n-bits n-3) * 2^(cost C n+cost C n+bits n+3) ≤ 2^n := by
  obtain ⟨n₀,h,e⟩ := eventual (4*C+4) 6
  refine ⟨n₀,?_⟩
  intro n hn
  have l := h.trans hn
  have a := (bits_bounds l).2.trans (ones n).2.2
  have b : 2*cost C n + bits n + 3 ≤ n := by
    have w : 1 ≤ scale n ^ 6 := Nat.pow_pos (ones n).1
    have t := e n hn
    rw [show (4*C+4)*scale n^6 = 2*cost C n+4*scale n^6 by unfold cost;ring] at t
    omega
  refine ⟨logarithmic A hc l le_rfl le_rfl (by omega),?_⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end PolylogExtractors.Harvest.Scale

end

/-! ## A product expansion at the accuracy of an entire transcript -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}

theorem product {s : Finset (Fin u)} (a : Fin u → Word n → Word n → Prop)
    (h : ∀ j, Low (fun x y => sign (a j x y)) v) :
    WalshRank.PRank (fun x y => ∏ j ∈ s, sign (a j x y))
      ((2 * 2^v) ^ (66 * (2*u + (2*u+(u+4))))) ((2:ℝ)^(2*u+(u+4)))⁻¹ := by
  let f : ↥s → WalshRank.Table n := fun j x y => sign (a j x y)
  have hs : ∀ j, WalshRank.IsSign (f j) := fun j x y => by
    unfold f sign
    split <;> simp
  have hcard : Fintype.card ↥s ≤ u := by simpa using s.card_le_univ
  obtain ⟨Ω, inst, p, M, hp, hsum, hM, he⟩ :=
    WalshRank.Product.product_rank n (2^v) (2*u+(u+4)) ↥s f (Nat.one_le_pow _ _ (by decide))
      hs (fun j => h j)
  refine ⟨Ω, inst, p, M, hp, hsum, ?_, ?_⟩
  · intro w
    refine (hM w).trans (Nat.pow_le_pow_right (by positivity) ?_)
    omega
  intro x y
  have e : (∏ i : s, f i x y) = ∏ j ∈ s, sign (a j x y) :=
    s.prod_attach (fun j => sign (a j x y))
  simpa only [e] using he x y

theorem budget (u v : ℕ) :
    2^(2*u) * (2*2^v)^(66 * (2*u+(2*u+(u+4)))) ≤ 2^((332*(v+1)+1)*(u+4)) := by
  rw [show 2 * 2^v = 2^(v+1) by rw [pow_succ,mul_comm],← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

end PolylogExtractors.Question

end

/-! ## Every function of the transcript fits the same observation parameter -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}

theorem event
    (a : Word u → Fin u → Word n → Word n → Prop) (A : Word n → Word n → Word u)
    (h : ∀ i j, Low (fun x y => sign (a i j x y)) v)
    (e : ∀ i x y, A x y = i ↔ ∀ j, a i j x y) (B : Word u → Prop) :
    LevelTest (fun x y => sign (B (A x y))) (332*(v+1)) (u+4) := by
  refine ⟨?_,?_⟩
  · intro x y
    by_cases h : B (A x y) <;> simp [sign,h]
  let f := fun (t : Word u × Finset (Fin u)) (x y : Word n) =>
    ∏ j ∈ t.2, sign (a t.1 j x y)
  let c := fun (t : Word u × Finset (Fin u)) => sign (B t.1) / (2:ℝ)^u
  have hcard : Fintype.card (Word u × Finset (Fin u)) = 2^(2*u) := by
    simp [Word, two_mul, pow_add]
  have hf : (fun x y => sign (B (A x y))) = fun x y => ∑ t, c t * f t x y :=
    funext fun x => funext fun y =>
      (Path.paths (fun i j => a i j x y) (A x y) (fun i => e i x y) B).symm
  rw [hf]
  obtain ⟨Ω, inst, p, M, hp, hs, hM, he⟩ := Path.lincomb c f
    (fun t => product (s := t.2) (a t.1) (h t.1))
  refine ⟨Ω, inst, p, M, hp, hs, ?_, ?_⟩
  · intro w
    refine (hM w).trans ?_
    rw [hcard]
    exact budget u v
  intro x y
  refine (he x y).trans ?_
  rw [hcard, pow_add]
  push_cast
  field_simp
  exact le_rfl

theorem adaptive
    (a : Word u → Fin u → Word n → Word n → Prop) (A : Word n → Word n → Word u)
    (h : ∀ i j, Low (fun x y => sign (a i j x y)) v)
    (e : ∀ i x y, A x y = i ↔ ∀ j, a i j x y) (B : Word u → Word u) :
    Observed (fun x y => B (A x y)) (332*(v+1)) :=
  fun i => event a A h e (fun t => B t = i)

end PolylogExtractors.Question

end

/-! ## A single bounded-rank sign at the observation precision -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}

theorem raise {z : ℕ} (hz : 1 ≤ z) {F : Word n → Word n → ℝ}
    (hf : WalshRank.IsSign F) (h : Low F v) :
    LevelTest F (32*(v+1)) z := by
  obtain ⟨Ω,i,p,M,hp,hs,hM,he⟩ := WalshRank.amplify n (2^v) z F
    (Nat.one_le_pow _ _ (by decide)) hz hf h
  refine ⟨hf,Ω,i,p,M,hp,hs,?_,?_⟩
  · intro w
    refine (hM w).trans ?_
    rw [← pow_succ' (2:ℕ) v,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  simpa only [one_div] using he

theorem single {A : Word n → Word n → Word u} (a : Allowed A v) :
    Observed A (32*(v+1)) := by
  intro i
  apply raise (v:=v) (by omega) _ (a i)
  intro x y
  by_cases h : A x y = i <;> simp [sign,h]

end PolylogExtractors.Question

end

/-! ## A circuit for an individual question or its complement -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}
open WalshRank.Gates
open WalshRank.Gates renaming phase → gatePhase
variable {S d : ℕ}

private theorem lift_leaf {f : WalshRank.Table n} (h : Leaf 1 f) : Computes S (n+1) d f := by
  obtain ⟨hs, m, hm, tests⟩ := h
  exact .input ⟨hs, m, hm.trans (Nat.succ_pos n), tests⟩

private theorem disjunction (F : Fin u → Word n → Word n → Prop) :
    gate (fun i x y => gatePhase (F i x y)) = fun x y => gatePhase (∃ i, F i x y) := by
  have hit (p : Prop) : gatePhase p = -1 ↔ p := by
    by_cases hp : p <;> norm_num [gatePhase, hp]
  funext x y
  simp only [gate, hit]

-- The comparison leaf sets the common budget. Equality uses only the labels attained
-- on the two finite domains, even when the label type is infinite.
private theorem compile {F : Word n → Word n → Prop} (h : ObservationTree S d F) :
    Computes S (n+1) d (fun x y => gatePhase (F x y)) := by
  induction h with
  | rect a b => exact lift_leaf (rectangle_leaf n a b)
  | eq a b => exact lift_leaf (equality_leaf n _ a b)
  | cmp a b => exact .input (comparison_leaf n a b)
  | affine H p => exact lift_leaf (affine_leaf n H p)
  | @neg _ F _ ih =>
    have e : (fun x y => gatePhase (¬ F x y)) = -(fun x y => gatePhase (F x y)) := by
      funext x y
      by_cases hxy : F x y <;> simp [gatePhase, hxy]
    rw [e]
    exact .neg ih
  | join F width _ ih =>
    rw [← disjunction F]
    exact .join _ width ih

@[expose] def Questions : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ K : ℕ, 1 ≤ K ∧
    ∀ n L : ℕ, 1 ≤ L → ∀ f : Word n → Word n → Prop,
      ObservationTree (2^L) d f →
      Low (fun x y => sign (f x y)) (K * L^(2*d-1) * (L+Nat.clog 2 (n+1)))

theorem circuits : Questions := by
  intro d hd
  obtain ⟨K,hk,a⟩ := formula_rank d hd
  refine ⟨K,hk,?_⟩
  intro n L hl f hf
  have h := a n (2^L) (n+1) L (Nat.clog 2 (n+1)) _ hl le_rfl
    (Nat.le_pow_clog (by decide) _) (compile (ObservationTree.neg hf))
  have he : (fun x y => gatePhase (¬f x y)) = fun x y => sign (f x y) := by
    funext x y
    by_cases hx : f x y <;> simp [gatePhase,sign,hx]
  rw [← he]
  exact h.2

end PolylogExtractors.Question

end

/-! ## An explicit polylogarithmic entropy budget for each depth and size exponent -/

section

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

variable {A C n d a K : ℕ}

theorem rank_bound (K d : ℕ) (hn : 2 ≤ n) (ha : 1 ≤ a) {L : ℕ} (hl : L ≤ scale n ^ a) :
    K*L^(2*d-1)*(L+Nat.clog 2 (n+1)) ≤ rank d a K n := by
  have h := (ones n).1
  have t : Nat.clog 2 (n+1) ≤ scale n^a :=
    (Nat.clog_mono_right 2 (show n+1 ≤ 2*n by omega)).trans ((Nat.le_add_left _ _).trans
      (Nat.le_self_pow (by omega : a ≠ 0) (scale n)))
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hl (2*d-1)))
    (show L+Nat.clog 2 (n+1) ≤ 2*scale n^a by omega)).trans ?_
  rw [show K*(scale n^a)^(2*d-1)*(2*scale n^a) = 2*K*scale n^(a*(2*d-1)+a) by
    rw [pow_add,pow_mul];ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (Nat.le_add_right _ _))

theorem eligible (A : ℕ) (m : Mode) (hc : 1 ≤ C) (hn : 2 ≤ n) {x y : ℕ}
    (hx : x ≤ n) (hy : y ≤ n) (h : price C K * scale n ^ power d a ≤ min x y) :
    (task d a K n x y).standard A C m ∧ (task d a K n x y).u = 1 ∧
      2 ≤ (task d a K n x y).r := by
  have ⟨b,e⟩ := bits_bounds hn
  have ⟨t,u,_⟩ := ones n
  have hv : 1 ≤ price C K := Nat.mul_pos (Nat.mul_pos (by decide) hc)
    (Nat.pow_pos (by omega))
  have hr : rank d a K n+scale n^2 ≤ (2*K+1)*scale n ^ degree d a := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right t (Nat.le_add_left _ _)) _
  refine ⟨⟨(show 1 ≤ n by omega),hx,hy,.inl
    ⟨Nat.le_trans (Nat.mul_pos hv (Nat.pow_pos t)) h,.inl ?_⟩⟩,rfl,(show 2 ≤ 2*bits n-2 by omega)⟩
  change C*(scale n+1+(2*bits n-2))*(rank d a K n+scale n^2)^2 ≤ min x y
  refine le_trans ?_ h
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left C (show scale n+1+(2*bits n-2) ≤
    4*scale n^2 by omega)) (Nat.pow_le_pow_left hr _)).trans_eq ?_
  unfold price power
  rw [pow_add (scale n) 2 (degree d a*2),pow_mul (scale n) (degree d a) 2]
  ring

end PolylogExtractors.Harvest.Scale

end

/-! ## Using a predicted bit as the observation -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

variable {n m u ρ : ℕ} {p : Goal} {mode : Mode}

abbrev raised (p : Goal) : Goal := ⟨⟨p.n,p.k₁,p.k₂,p.u,32*(p.ρ+1)⟩,p.r⟩

theorem original {F : Word p.n × Word p.n → Word m}
    (h : withError (raised p) mode F) : withError p mode F := by
  intro ε he hr μ ν A a b t
  refine h ε he hr μ ν A a b ?_
  intro i
  obtain ⟨g,Ω,J,q,M,hq,hs,r,w⟩ := t i
  exact ⟨g,Ω,J,q,M,hq,hs,fun x => (r x).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by change p.ρ+1 ≤ 32*(p.ρ+1)+1;omega))),w⟩

theorem question (hu : u = 1) (G : Word n → Word n → Prop)
    (h : Low (fun x y => sign (G x y)) ρ) :
    ∃ A : Word n → Word n → Word u, Observed A (32*(ρ+1)) ∧ ∀ x y, A x y = 0 ↔ G x y := by
  subst u
  let A : Word n → Word n → Word 1 := fun x y _ => if G x y then 0 else 1
  refine ⟨A, Question.single ?_, ?_⟩
  · intro i
    simp only [funext_iff, Fin.forall_fin_one, A]
    exact Low.answer G h (i 0)
  intro x y
  by_cases e : G x y <;> simp [A, e, funext_iff]

end PolylogExtractors.Harvest

end

/-! ## Absorbing the one-question overhead in all three entropy bounds -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

variable {p : Goal} {m : Mode} {A C b d ρ : ℕ}

theorem overhead (hd : 1 ≤ d) :
    C*b*(32*(ρ+1)+d)^2 ≤ 1089*C*b*(ρ+d)^2 := by
  have e := Nat.pow_le_pow_left (show 32*(ρ+1)+d ≤ 33*(ρ+d) by omega) 2
  exact (Nat.mul_le_mul_left (C*b) e).trans_eq (by ring)

theorem allowance (h : p.standard A (1089*C) m) : (raised p).standard A C m := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rcases h.2.2.2 with ⟨k,w⟩|w
  · left
    refine ⟨k,w.imp (fun t => ?_) (fun t => ?_)⟩
    · exact (overhead (by have e : 1 ≤ scale p.n := by unfold scale;omega
                          exact one_le_pow₀ e)).trans t
    exact (Nat.mul_le_mul_right _ (overhead le_rfl)).trans t
  right
  let L := scale p.n + p.lack m + p.r
  change C*((32*(p.ρ+1)+1)^2*L) ≤ p.small
  change 1089*C*((p.ρ+1)^2*L) ≤ p.small at w
  rw [Nat.mul_comm _ L,←Nat.mul_assoc] at w ⊢
  exact (overhead le_rfl).trans w

end PolylogExtractors.Harvest

end
