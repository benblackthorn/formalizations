module

public import PEArcProof

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # Events read from the full view of an ordered list -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

/-- Probability that a finite sampler meets the event. -/
@[expose] def chance {X : Type} [Fintype X] (u : X → ℝ) (A : X → Prop) :=
  Mosaic.Joint.prob u A

/-- Converse assumptions of correctness and list privacy for m, b and t ≥ 2. -/
structure Safe (p : Params) (d : Bool) (t : ℕ)
    (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m) : Prop where
  message : 2 ≤ p.m
  accuracy : 2 ≤ p.b
  steps : 2 ≤ t
  source : ∀ z, Source (μ z) 0
  correct : ∀ z s, 0 < μ z s → D s = some z
  secure : PrivateList p d t μ D

/-- An allowed transcript and t reports determine the event on every state pair. -/
@[expose] def Visible (p : Params) (d : Bool) (t : ℕ) (D : Decoder p.n p.m)
    (A : WordPair p.n → Prop) :=
  ∃ (L : WordPair p.n → WordPair p.ℓ), Protocol p.ℓ p.ℓ L ∧
    ∃ (F : Request p.n p.m p.ℓ), Permitted d F ∧
    ∃ (U : WordPair p.ℓ → (Fin t → Report p.m) → Prop),
      ∀ s, U (L s) (history D F (L s) s t) ↔ A s

theorem independent_source (n : ℕ) : Source (independent n) 0 := by
  refine History.source_zero (fun s => by unfold independent fair; positivity) ?_
  simpa only [mul_one,Code.ambient,Avg.const] using Code.ambient_sum (n := n) (fun _ _ => 1)

theorem visible_event (src : ∀ z, Source (μ z) 0) (secure : PrivateList p d t μ D)
    {A : WordPair p.n → Prop} (v : Visible p d t D A)
    (z : Word p.m) :
    chance (μ z) A ≤ chance (independent p.n) A + 1/(2:ℝ)^p.b := by
  obtain ⟨L,l,F,u,P,e⟩ := v
  let W := fun s => (L s,history D F (L s) s t)
  let U := fun r : WordPair p.ℓ × (Fin t → Report p.m) => if P r.1 r.2 then (1:ℝ) else 0
  have h : unitTest U := by intro x; unfold U; split <;> norm_num
  have b := independent_source p.n
  have q := History.source_zero (Net.marg_pos b.1 W) ((Net.marg_sum _ _).trans b.2.1)
  have x := (test_bound (src z) q W U h).trans
    (add_le_add le_rfl (secure L l F u z))
  rw [test_label] at x
  simpa only [chance,Mosaic.Joint.prob,U,W,e] using x

end Limit

end PolylogExtractors.SplitState

end

/-! ## The unchanged marker can test any one-state event -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

theorem witness {X : Type} [Fintype X] {u : X → ℝ} (a : Source u 0) : ∃ x, 0 < u x := by
  by_contra! h
  exact one_ne_zero (a.2.1.symm.trans (sum_eq_zero fun x _ => le_antisymm (h x) (a.1 x)))

theorem Safe.positive (a : Safe p d t μ D) : 0 < p.n := by
  by_contra! h
  obtain ⟨z,e⟩ := other (show 1 ≤ p.m by have := a.message; omega) 0
  obtain ⟨x,x'⟩ := witness (a.source 0)
  obtain ⟨y,y'⟩ := witness (a.source z)
  have w : ∀ i j : Word p.n, i = j := fun i j => by
    funext k
    exact False.elim (by have := k.isLt; omega)
  have u : x = y := Prod.ext (w _ _) (w _ _)
  exact e (Option.some.inj ((a.correct 0 x x').symm.trans
    ((congrArg D u).trans (a.correct z y y'))))

/-- Fix words satisfying the predicate and complement every bit of all other words. -/
@[expose] def flip {n : ℕ} (A : Word n → Prop) (x : Word n) :=
  if A x then x else x + fun _ => 1

theorem unchanged {n : ℕ} (h : 0 < n) (A : Word n → Prop) (x : Word n) :
    flip A x = x ↔ A x := by
  rw [flip]
  split
  · next e => exact iff_of_true rfl e
  next e =>
    refine iff_of_false (fun b => ?_) e
    have u := add_left_cancel (b.trans (add_zero x).symm)
    exact one_ne_zero (congrFun u ⟨0,h⟩)

theorem same_iff {n m : ℕ} (D : Decoder n m) (a : LocalMaps n) (s : WordPair n) :
    report D a s = none ↔ a.1 s.1 = s.1 ∧ a.2 s.2 = s.2 := by
  simp [report,Prod.ext_iff]

theorem marker (h : 0 < p.n) (u : 1 ≤ t)
    (A B : Word p.n → Prop) : Visible p d t D (fun s => A s.1 ∧ B s.2) := by
  cases t with
  | zero => omega
  | succ t =>
    refine ⟨_,.stop,fun _ _ _ => (flip A,flip B),Or.inr (fun _ _ _ _ => rfl),
      fun _ w => w 0 = none,?_⟩
    intro s
    simp only [history,Fin.cons_zero,same_iff,unchanged h]

end Limit

end PolylogExtractors.SplitState

end

/-! ## A common set of symbols available from either fixed opposite state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

/-- Messages reachable by changing the left share alone and also by changing the right alone. -/
@[expose] def reachable {n m : ℕ} (D : Decoder n m) (s : WordPair n) :=
  univ.filter fun z => (∃ x, D (x,s.2) = some z) ∧ ∃ y, D (s.1,y) = some z

theorem certain {X : Type} [Fintype X] {u : X → ℝ} (a : Source u 0)
    {A : X → Prop} (h : ∀ x, 0 < u x → A x) : chance u A = 1 := by
  refine Eq.trans (sum_congr rfl fun x _ => ?_) a.2.1
  rcases (a.1 x).eq_or_lt with e|e
  · rw [← e,zero_mul]
  rw [ite_eq_left (h x e),mul_one]

theorem Safe.available (a : Safe p d t μ D) (z : Word p.m) :
    1-1/(2:ℝ)^p.b ≤ chance (independent p.n) (fun s => z ∈ reachable D s) := by
  have v : Visible p d t D (fun s => z ∈ reachable D s) := by
    simp only [reachable,mem_filter,mem_univ,true_and]
    simp only [and_comm (a := ∃ x, D (x,_) = some z)]
    exact marker a.positive (by have := a.steps; omega)
      (fun x => ∃ y, D (x,y) = some z) (fun y => ∃ x, D (x,y) = some z)
  have h := visible_event a.source a.secure v z
  rw [certain (A := fun s => z ∈ reachable D s) (a.source z) (fun s w => mem_filter.mpr
    ⟨mem_univ _,⟨s.1,a.correct z s w⟩,⟨s.2,a.correct z s w⟩⟩)] at h
  exact sub_le_iff_le_add.mpr h

theorem Safe.quarter (a : Safe p d t μ D) : 1/(2:ℝ)^p.b ≤ 1/4 := by
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) a.accuracy))

/-- If every message occurs with probability at least `L`, a common bound on
the list sizes is at least `L` times the size of the message space. -/
theorem hit_capacity {X : Type} [Fintype X] {ω : X → ℝ} {m C : ℕ} {L : ℝ}
    (source : Source ω 0) (S : X → Finset (Word m))
    (hit : ∀ z, L ≤ chance ω (fun x => z ∈ S x)) (cap : ∀ x, (S x).card ≤ C) :
    L ≤ (C : ℝ) / 2^m := by
  have h := Avg.ge hit
  unfold chance Mosaic.Joint.prob at h
  rw [Avg.sum] at h
  refine h.trans (le_trans ?_ (show (∑ x, ω x * ((C:ℝ)/2^m)) = (C:ℝ)/2^m by
    rw [← sum_mul,source.2.1,one_mul]).le)
  refine sum_le_sum fun x _ => ?_
  rw [Avg.cmul]
  refine mul_le_mul_of_nonneg_left ?_ (source.1 _)
  refine (Avg.cong ?_).le.trans ((avg_hit (S x)).le.trans ?_)
  · intro z
    congr 1
  exact div_le_div_of_nonneg_right (by exact_mod_cast cap x) (by positivity)

theorem pick_half {n m : ℕ} {ω : WordPair n → ℝ} (D : Decoder n m)
    (hm : 1 ≤ m) (source : Source ω 0)
    (hit : ∀ z, 1/2 ≤ chance ω (fun s => z ∈ reachable D s)) :
    ∃ s, 2^(m-1) ≤ (reachable D s).card := by
  obtain ⟨s,_,u⟩ := exists_max_image univ (fun x => (reachable D x).card) univ_nonempty
  have e := hit_capacity (C := (reachable D s).card) source (reachable D) hit
    (fun x => u x (mem_univ _))
  have v := (le_div_iff₀ (by positivity)).mp e
  have y : m-1+1 = m := by omega
  rw [show (2:ℝ)^m = 2^(m-1)*2 by rw [← pow_succ,y]] at v
  exact ⟨s,by exact_mod_cast (show (2:ℝ)^(m-1) ≤ (reachable D s).card by linarith only [v])⟩

theorem Safe.pick (a : Safe p d t μ D) : ∃ s, 2^(p.m-1) ≤ (reachable D s).card := by
  refine pick_half D (by have := a.message; omega) (independent_source p.n) fun z => ?_
  exact (show (1:ℝ)/2 ≤ 1-1/2^p.b by linarith only [a.quarter]).trans (a.available z)

end Limit

end PolylogExtractors.SplitState

end

/-! ## Reserving half the messages for communication -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

/-- Disjoint target and signal alphabets. Each side can send all signals against one fixed
partner. -/
structure Alphabet (p : Params) (D : Decoder p.n p.m) where
  /-- Injective labeling of the messages reserved for the restricted encoding experiment. -/
  target : Word (p.m-1) ↪ Word p.m
  /-- Distinct signaling messages disjoint from the target messages. -/
  symbol : Word (p.m-1) ↪ Word p.m
  distinct : ∀ i j, target i ≠ symbol j
  /-- Fixed left state enabling every signal through variation of the right state. -/
  sx : Word p.n
  /-- Fixed right state enabling every signal through variation of the left state. -/
  sy : Word p.n
  /-- Left states realizing each signal when paired with `sy`. -/
  X : Word (p.m-1) → Word p.n
  /-- Right states realizing each signal when paired with `sx`. -/
  Y : Word (p.m-1) → Word p.n
  left : ∀ i, D (X i,sy) = some (symbol i)
  right : ∀ i, D (sx,Y i) = some (symbol i)

/-- Reserve half the messages as symbols. The complementary half supplies
the targets, so a target can never be mistaken for a symbol. -/
theorem Alphabet.of_reachable (hm : 1 ≤ p.m)
    (h : ∃ s, 2^(p.m-1) ≤ (reachable D s).card) : Nonempty (Alphabet p D) := by
  obtain ⟨s,b⟩ := h
  obtain ⟨G,u,c⟩ := exists_subset_card_eq b
  let e : Word (p.m-1) ≃ ↥G := Fintype.equivOfCardEq (by rw [Fintype.card_coe,c,TV.card])
  have c' : Gᶜ.card = 2^(p.m-1) := by
    have y : p.m-1+1 = p.m := by omega
    rw [card_compl,TV.card,c,show 2^p.m = 2^(p.m-1)*2 by rw [← pow_succ,y]]
    omega
  let f : Word (p.m-1) ≃ ↥(Gᶜ : Finset (Word p.m)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,c',TV.card])
  have r (i) := (mem_filter.mp (u (e i).property)).2
  choose X hx using fun i => (r i).1
  choose Y hy using fun i => (r i).2
  refine ⟨⟨⟨fun i => f i,fun _ _ h => f.injective (Subtype.ext h)⟩,
    ⟨fun i => e i,fun _ _ h => e.injective (Subtype.ext h)⟩,?_,s.1,s.2,X,Y,hx,hy⟩⟩
  intro i j w
  exact mem_compl.mp (f i).property (show (f i).val ∈ G from
    (show (f i).val = (e j).val from w) ▸ (e j).property)

theorem Safe.alphabet (a : Safe p d t μ D) : Nonempty (Alphabet p D) :=
  Alphabet.of_reachable (by have := a.message; omega) a.pick

end Limit

end PolylogExtractors.SplitState

end

/-! ## Sending a reserved symbol on either side -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

namespace Alphabet
variable (A : Alphabet p D)

/-- Recover the signal index from its report, with arbitrary output for other reports. -/
@[expose] def read (r : Report p.m) : Word (p.m-1) :=
  Function.invFun (fun i => some (some (A.symbol i))) r

theorem decode (j : Word (p.m-1)) : A.read (some (some (A.symbol j))) = j :=
  Function.leftInverse_invFun (f := fun i => some (some (A.symbol i)))
    (fun _ _ h => A.symbol.injective (Option.some.inj (Option.some.inj h))) j

/-- Transmit a label of the left state by fixing the right state to `sy`. -/
@[expose] def sendX (f : Word p.n → Word (p.m-1)) : LocalMaps p.n := (A.X ∘ f,fun _ => A.sy)
/-- Transmit a label of the right state by fixing the left state to `sx`. -/
@[expose] def sendY (f : Word p.n → Word (p.m-1)) : LocalMaps p.n := (fun _ => A.sx,A.Y ∘ f)

theorem getX (f : Word p.n → Word (p.m-1)) {i s} (v : D s = some (A.target i)) :
    A.read (report D (A.sendX f) s) = f s.1 := by
  have q := A.left (f s.1)
  have b : (A.X (f s.1),A.sy) ≠ s := fun e =>
    A.distinct i _ (Option.some.inj (v.symm.trans ((congrArg D e.symm).trans q)))
  simp only [report,sendX,Function.comp_apply,ite_eq_right b,q,decode]

theorem getY (f : Word p.n → Word (p.m-1)) {i s} (v : D s = some (A.target i)) :
    A.read (report D (A.sendY f) s) = f s.2 := by
  have q := A.right (f s.2)
  have b : (A.sx,A.Y (f s.2)) ≠ s := fun e =>
    A.distinct i _ (Option.some.inj (v.symm.trans ((congrArg D e.symm).trans q)))
  simp only [report,sendY,Function.comp_apply,ite_eq_right b,q,decode]

/-- Decode target messages to their indices, preserving rejection and mapping other messages
arbitrarily. -/
@[expose] def restrictD : Decoder p.n (p.m-1) := fun s =>
  (D s).map (Function.invFun A.target)

theorem restrict_ok (a : Safe p d t μ D) (i : Word (p.m-1)) (s : WordPair p.n)
    (v : 0 < μ (A.target i) s) : A.restrictD s = some i := by
  rw [restrictD,a.correct _ _ v]
  exact congrArg some (Function.leftInverse_invFun A.target.injective i)

end Alphabet
end Limit

end PolylogExtractors.SplitState

end

/-! ## Lists of local instructions and their prefix histories -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

/-- Replace the call at index `t`, leaving every other request unchanged. -/
@[expose] def appendCall (F : Request n m ℓ)
    (C : WordPair ℓ → (Fin t → Report m) → LocalMaps n) : Request n m ℓ :=
  fun w j h => if e : j = t then C w (e ▸ h) else F w j h

theorem append_before (F : Request n m ℓ) (D : Decoder n m)
    (C : WordPair ℓ → (Fin t → Report m) → LocalMaps n)
    (w : WordPair ℓ) (s : WordPair n) {j : ℕ} (h : j ≤ t) :
    history D (appendCall F C) w s j = history D F w s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [history,history,ih (by omega)]
    simp only [appendCall,dite_eq_right (show j ≠ t by omega)]

theorem append_after (F : Request n m ℓ) (D : Decoder n m)
    (C : WordPair ℓ → (Fin t → Report m) → LocalMaps n)
    (w : WordPair ℓ) (s : WordPair n) :
    history D (appendCall F C) w s (t+1) =
      Fin.cons (report D (C w (history D F w s t)) s) (history D F w s t) := by
  rw [history,append_before F D C w s le_rfl]
  simp [appendCall]

theorem fixed_calls (D : Decoder n m) (C : Fin t → LocalMaps n) :
    ∃ F : Request n m ℓ, (∀ w j h g, F w j h = F w j g) ∧
      ∀ w s i, history D F w s t i = report D (C i) s := by
  induction t with
  | zero => exact ⟨fun _ _ _ => (id,id),fun _ _ _ _ => rfl,fun _ _ i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨F,k,v⟩ := ih (fun i => C i.succ)
    refine ⟨appendCall F (t := t) (fun _ _ => C 0),?_,?_⟩
    · intro w j h g
      unfold appendCall
      split
      · rfl
      exact k w j h g
    intro w s i
    rw [append_after]
    cases i using Fin.cases
    · rfl
    next j => exact v w s j

end Limit

end PolylogExtractors.SplitState

end

/-! ## Testing two labels on the selected messages -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

/-- For each pair of labels, one reference law bounds the probability of every
label event for every message up to additive error `ε`. -/
@[expose] def Labels (μ : Word k → WordPair n → ℝ) (a b : ℕ) (ε : ℝ) :=
  ∀ (f : Word n → Word a) (g : Word n → Word b),
  ∃ R : WordPair n → Word a × Word b, ∀ z (P : Word a × Word b → Prop),
    chance (μ z) (fun s => P (f s.1,g s.2)) ≤ chance (independent n) (P ∘ R) + ε

/-- A bijection to an ℓ-bit word and r additional k-bit words. -/
@[expose] def pack (ℓ r k : ℕ) :
    Word (ℓ+r*k) ≃ Word ℓ × (Fin r → Word k) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add]
    rw [Nat.mul_comm r k,pow_mul])

variable {p : Params} {d : Bool} {D : Decoder p.n p.m} {ν : Word p.m → WordPair p.n → ℝ}

theorem Safe.labels (a : Safe p d t ν D) (A : Alphabet p D) {r u : ℕ}
    (f : Word p.n → Word r) (g : Word p.n → Word u)
    (R : WordPair p.n → Word r × Word u)
    (ok : ∀ i s, D s = some (A.target i) → R s = (f s.1,g s.2))
    (v : ∀ P : Word r × Word u → Prop, Visible p d t D (P ∘ R)) :
    ∀ z (P : Word r × Word u → Prop),
      chance ((ν ∘ A.target) z) (fun s => P (f s.1,g s.2)) ≤
        chance (independent p.n) (P ∘ R) + 1/2^p.b := by
  intro z P
  refine le_trans (le_of_eq ?_) (visible_event a.source a.secure (v P) (A.target z))
  refine sum_congr rfl fun s _ => ?_
  rcases ((a.source (A.target z)).1 s).eq_or_lt with e|e
  · simp only [Function.comp_apply,← e,zero_mul]
  simp only [Function.comp_apply,ok _ _ (a.correct _ _ e)]

end Limit

end PolylogExtractors.SplitState

end
