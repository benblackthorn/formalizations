module

public import PECodecFeedbackLimit

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # Transfer of a test between two finite image laws -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {p : X → ℝ} {q : Y → ℝ} {f : X → Z} {g : Y → Z} {ε : ℝ}

theorem compare (hp : Source p 0) (hq : Source q 0)
    (h : tv (marginalLaw p f) (marginalLaw q g) ≤ ε) (U : Z → ℝ)
    (u : ∀ t, 0 ≤ U t ∧ U t ≤ 1) :
    ∑ x, p x * U (f x) ≤ (∑ y, q y * U (g y)) + ε := by
  have r := History.source_zero (Net.marg_pos hq.1 g) (label_mass hq g)
  rw [← test_label q g U]
  exact (test_bound hp r f U u).trans (add_le_add le_rfl h)

open Limit in
theorem event (hp : Source p 0) (hq : Source q 0)
    (h : tv (marginalLaw p f) (marginalLaw q g) ≤ ε) (P : Z → Prop) :
    chance p (P ∘ f) ≤ chance q (P ∘ g) + ε :=
  compare hp hq h (fun z => if P z then 1 else 0) (fun _ => by split <;> norm_num)

end PolylogExtractors.SplitState.Copies

end

/-! ## Comparison on output events that exclude copies -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n m t b : ℕ} {μ : Word m → WordPair n → ℝ} {D : WordPair n → Word m}

structure Valid (t b : ℕ) (μ : Word m → WordPair n → ℝ) (D : WordPair n → Word m) : Prop where
  message : 2 ≤ m
  reports : 2 ≤ t
  accuracy : 4 ≤ b
  source : ∀ z, Source (μ z) 0
  correct : ∀ z s, 0 < μ z s → D s = z
  simulated : CopySymbols t μ D (1/(2:ℝ)^b)

theorem Valid.small (h : Valid t b μ D) : 1/(2:ℝ)^b ≤ 1/16 :=
  one_div_le_one_div_of_le (by norm_num)
    ((show (16:ℝ) = 2^4 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) h.accuracy))

/-- If a successful list cannot contain the first message, the very same
simulator sample still succeeds when the message is changed. -/
theorem Valid.transfer (h : Valid t b μ D) (z z' : Word m)
    (F : Fin t → LocalMaps n) (P : (Fin t → Word m) → Prop)
    (avoid : ∀ u, P u → ∀ i, u i ≠ z)
    (A : WordPair n → Prop) (e : ∀ s, P (decodedList D F s) ↔ A s) :
    chance (μ z) A ≤ chance (μ z') A + 2 * (1/(2:ℝ)^b) := by
  obtain ⟨ρ,a,v⟩ := h.simulated F
  have sub : chance ρ (P ∘ substitute z) ≤ chance ρ (P ∘ substitute z') := by
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (a.1 _)
    by_cases d : P (substitute z u)
    · have eq : substitute z u = substitute z' u := by
        funext i
        have r := avoid _ d i
        simp only [substitute] at r ⊢
        cases f : u i with
        | some w => rfl
        | none => exact (r (by rw [f]; rfl)).elim
      simp only [Function.comp_apply,eq,le_refl]
    simp [Function.comp_apply,d]
    split <;> norm_num
  have u := event (h.source z) a (v z) P
  have w := event (h.source z') a (v z') (fun x => ¬ P x)
  have y : P ∘ decodedList D F = A := funext fun s => propext (e s)
  change chance (μ z') (fun s => ¬ (P ∘ decodedList D F) s) ≤
    chance ρ (fun u => ¬ (P ∘ substitute z') u) + _ at w
  rw [y,complement (h.source z') A,complement a (P ∘ substitute z')] at w
  rw [y] at u
  linarith only [u,w,sub]

end PolylogExtractors.SplitState.Copies

end

/-! ## Transmitting a predicate without a copy -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n m t b : ℕ} {μ : Word m → WordPair n → ℝ} {D : WordPair n → Word m}

theorem Valid.signal (h : Valid t b μ D) (z : Word m) (P : WordPair n → Prop)
    (yes : ∀ s, D s = z → P s) (G : Word n → Word m) {x y : Word n} (u : G x ≠ G y)
    (w : ∀ i j, ∃ f : LocalMaps n, ∀ s : WordPair n,
      D (f.1 s.1,f.2 s.2) = G (if P s then i else j)) :
    1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) P := by
  obtain ⟨i,j,e,l⟩ : ∃ i j, G i ≠ z ∧ G i ≠ G j := by
    by_cases a : G x = z
    · exact ⟨y,x,a ▸ u.symm,u.symm⟩
    exact ⟨x,y,a,u⟩
  obtain ⟨f,c⟩ := w i j
  have a := h.transfer z 0 (fun _ => f) (fun q => ∀ r, q r = G i)
    (fun q g r => (g r).symm ▸ e) P (fun s => by
      constructor
      · intro q
        have d := q ⟨0,by have := h.reports; omega⟩
        change D (f.1 s.1,f.2 s.2) = G i at d
        by_contra p
        rw [c s,ite_eq_right p] at d
        exact l d.symm
      · intro p _
        exact (c s).trans (congrArg G (ite_eq_left p)))
  rw [certain (h.source z) (fun s k => yes s (h.correct _ _ k))] at a
  exact sub_le_iff_le_add.mpr a

theorem Valid.meets (h : Valid t b μ D) {P : WordPair n → Prop}
    (r : 1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) P) : ∃ s, D s = 0 ∧ P s := by
  by_contra! a
  have u : chance (μ 0) P = 0 := by
    refine sum_eq_zero fun s _ => ?_
    rcases ((h.source 0).1 s).eq_or_lt with e|e
    · rw [← e,zero_mul]
    rw [ite_eq_right (a s (h.correct _ _ e)),mul_zero]
  linarith only [u,r,h.small]

end PolylogExtractors.SplitState.Copies

end

/-! ## Both one-state supports under a single reference message -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n m t b : ℕ} {μ : Word m → WordPair n → ℝ} {D : WordPair n → Word m}

/-- If the decoder varies at a fixed right state, any test of the left
state can be sent. A test for reachability then forces variation on the
other side as well. -/
theorem Valid.access (h : Valid t b μ D) (z : Word m) :
    1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) (fun s => ∃ y, D (s.1,y) = z) ∧
    1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) (fun s => ∃ x, D (x,s.2) = z) := by
  let L := ∃ i j k, D (i,k) ≠ D (j,k)
  let R := ∃ i j k, D (k,i) ≠ D (k,j)
  have left (v : L) (a : Word m) :
      1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) (fun s => ∃ y, D (s.1,y) = a) := by
    obtain ⟨i,j,k,e⟩ := v
    exact h.signal a _ (fun s u => ⟨s.2,u⟩) (fun x => D (x,k)) (x:=i) (y:=j) e
      (fun x y => ⟨(fun r => if ∃ w, D (r,w) = a then x else y,fun _ => k),fun s => by
        simp; split <;> simp⟩)
  have right (v : R) (a : Word m) :
      1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) (fun s => ∃ x, D (x,s.2) = a) := by
    obtain ⟨i,j,k,e⟩ := v
    exact h.signal a _ (fun s u => ⟨s.1,u⟩) (fun y => D (k,y)) (x:=i) (y:=j) e
      (fun x y => ⟨(fun _ => k,fun r => if ∃ w, D (w,r) = a then x else y),fun s => by
        simp; split <;> simp⟩)
  obtain ⟨a,ne⟩ := other (by have := h.message; omega : 1 ≤ m) 0
  have l : L := by
    obtain ⟨s,c⟩ := witness (h.source 0)
    obtain ⟨w,d⟩ := witness (h.source a)
    by_cases e : D (s.1,s.2) = D (w.1,s.2)
    · have r : R := ⟨s.2,w.2,w.1,by rw [← e,h.correct _ _ c,h.correct _ _ d]; exact ne⟩
      obtain ⟨p,u,x,i⟩ := h.meets (right r a)
      exact ⟨p.1,x,p.2,by rw [i]; exact u.symm ▸ ne⟩
    exact ⟨s.1,w.1,s.2,e⟩
  obtain ⟨p,u,y,i⟩ := h.meets (left l a)
  exact ⟨left l z,right ⟨p.2,y,p.1,by rw [i]; exact u.symm ▸ ne⟩ z⟩

end PolylogExtractors.SplitState.Copies

end

/-! ## A pair of states supporting half the alphabet -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n m t b : ℕ} {μ : Word m → WordPair n → ℝ} {D : WordPair n → Word m}

theorem Valid.available (h : Valid t b μ D) (z : Word m) :
    1/2 ≤ chance (μ 0) (fun s => z ∈ reachable (some ∘ D) s) := by
  obtain ⟨l,r⟩ := h.access z
  let A (s : WordPair n) := ∃ y, D (s.1,y) = z
  let B (s : WordPair n) := ∃ x, D (x,s.2) = z
  have w : chance (μ 0) A + chance (μ 0) B ≤
      (∑ s, μ 0 s) + chance (μ 0) (fun s => z ∈ reachable (some ∘ D) s) := by
    unfold chance Mosaic.Joint.prob
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have e : z ∈ reachable (some ∘ D) s ↔ B s ∧ A s := by simp [reachable,B,A]
    by_cases x : A s <;> by_cases y : B s <;> simp [e,x,y,(h.source 0).1 s]
  change 1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) A at l
  change 1-2*(1/(2:ℝ)^b) ≤ chance (μ 0) B at r
  rw [(h.source 0).2.1] at w
  linarith only [w,l,r,h.small]

theorem Valid.pick (h : Valid t b μ D) :
    ∃ s, 2^(m-1) ≤ (reachable (some ∘ D) s).card := by
  let S := reachable (some ∘ D)
  have a := Avg.ge h.available
  unfold chance Mosaic.Joint.prob at a
  rw [Avg.sum] at a
  obtain ⟨s,_,u⟩ := exists_max_image univ (fun s => (S s).card) univ_nonempty
  have e : (1:ℝ)/2 ≤ (S s).card / (2:ℝ)^m := by
    refine a.trans ?_
    refine le_trans ?_ (show (∑ x, μ 0 x * ((S s).card/(2:ℝ)^m)) =
      (S s).card/(2:ℝ)^m by rw [← sum_mul,(h.source 0).2.1,one_mul]).le
    refine sum_le_sum fun x hx => ?_
    rw [Avg.cmul]
    refine mul_le_mul_of_nonneg_left ?_ ((h.source 0).1 _)
    refine (Avg.cong ?_).le.trans ((avg_hit (S x)).le.trans ?_)
    · intro i
      congr 1
    exact div_le_div_of_nonneg_right (by exact_mod_cast u x hx) (by positivity)
  have v := (le_div_iff₀ (by positivity)).mp e
  have y : m-1+1 = m := by have := h.message; omega
  rw [show (2:ℝ)^m = 2^(m-1)*2 by rw [← pow_succ,y]] at v
  exact ⟨s,by exact_mod_cast (show (2:ℝ)^(m-1) ≤ (S s).card by linarith only [v])⟩

end PolylogExtractors.SplitState.Copies

end

/-! ## Two equal alphabets with no common message -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n m t b : ℕ} {μ : Word m → WordPair n → ℝ} {D : WordPair n → Word m}

abbrev Menu (D : WordPair n → Word m) := Alphabet ⟨n,m,0,0⟩ (some ∘ D)

theorem Valid.alphabet (h : Valid t b μ D) : Nonempty (Menu D) := by
  obtain ⟨s,c⟩ := h.pick
  obtain ⟨G,u,a⟩ := exists_subset_card_eq c
  let e : Word (m-1) ≃ ↥G := Fintype.equivOfCardEq (by rw [Fintype.card_coe,a,TV.card])
  have d : Gᶜ.card = 2^(m-1) := by
    have q : m-1+1 = m := by have := h.message; omega
    rw [card_compl,TV.card,a,show 2^m = 2^(m-1)*2 by rw [← pow_succ,q]]
    omega
  let f : Word (m-1) ≃ ↥(Gᶜ : Finset (Word m)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,d,TV.card])
  have r (i) := (mem_filter.mp (u (e i).property)).2
  choose X hx using fun i => (r i).1
  choose Y hy using fun i => (r i).2
  refine ⟨⟨⟨fun i => f i,fun _ _ v => f.injective (Subtype.ext v)⟩,
    ⟨fun i => e i,fun _ _ v => e.injective (Subtype.ext v)⟩,?_,s.1,s.2,X,Y,hx,hy⟩⟩
  intro i j w
  exact mem_compl.mp (f i).property (show (f i).val ∈ G from
    (show (f i).val = (e j).val from w) ▸ (e j).property)

theorem Valid.restricted (h : Valid t b μ D) (A : Menu D)
    (i : Word (m-1)) (s : WordPair n) (v : 0 < μ (A.target i) s) :
    A.restrictD s = some i := by
  simp only [Alphabet.restrictD,Function.comp_apply,h.correct _ _ v]
  exact congrArg some (Function.leftInverse_invFun A.target.injective i)

end PolylogExtractors.SplitState.Copies

end

/-! ## Event comparisons between two messages suffice for the signed test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

@[expose] def PairTest (μ : Word k → WordPair n → ℝ) (a b : ℕ) (ε : ℝ) : Prop :=
  ∀ z z' (f : Word n → Word a) (g : Word n → Word b) (P : Word a × Word b → Prop),
    chance (μ z) (fun s => P (f s.1,g s.2)) ≤
      chance (μ z') (fun s => P (f s.1,g s.2)) + 2*ε

theorem PairTest.score (h : PairTest μ a b ε) (hμ : ∀ z, Source (μ z) 0)
    (z z' : Word k) (f : Word n → Word a) (g : Word n → Word b)
    (P : Word a × Word b → Prop) :
    ∑ s, (μ z s - μ z' s) * sign (P (f s.1,g s.2)) ≤ 4*ε := by
  have e := h z z' f g P
  have key (s : WordPair n) : (μ z s - μ z' s) * sign (P (f s.1,g s.2)) =
      2*(μ z s*(if P (f s.1,g s.2) then 1 else 0)) -
      2*(μ z' s*(if P (f s.1,g s.2) then 1 else 0)) - (μ z s - μ z' s) := by
    by_cases b : P (f s.1,g s.2) <;> simp [sign,b]
    ring
  simp only [key,sum_sub_distrib,← mul_sum,(hμ z).2.1,(hμ z').2.1]
  unfold chance Mosaic.Joint.prob at e
  linarith only [e]

theorem PairTest.bins (h : PairTest μ (a+1) (b+1) ε)
    (hμ : ∀ z, Source (μ z) 0) (z z' : Word k)
    (f : Word n → Word a) (g : Word n → Word b) (σ τ : Signs n) :
    ∑ j, |bilinear (bin (pair f g) (μ z - μ z') j) σ τ| ≤ 4*ε := by
  let V := fun j => bilinear (bin (pair f g) (μ z - μ z') j) σ τ
  have e := h.score hμ z z' (send f σ) (send g τ) (testPair V)
  simp only [pair_sign] at e
  refine le_trans ?_ e
  apply le_of_eq
  exact (sum_congr rfl fun j _ => (face_abs (V j)).symm).trans
    (transfer (pair f g) (μ z - μ z') σ τ (face ∘ V))

theorem PairTest.drop (h : PairTest μ (a+1) (b+1) ε) : PairTest μ a b ε := by
  intro z z' f g P
  exact h z z' (send f (fun _ => false)) (send g (fun _ => false))
    (fun i => P (fun j => i.1 j.succ,fun j => i.2 j.succ))

end Limit

end PolylogExtractors.SplitState

end

/-! ## Encoding two labels by literal symbols alone -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n m t b : ℕ} {μ : Word m → WordPair n → ℝ} {D : WordPair n → Word m}

private def pieces (r k : ℕ) : Word (r*k) ≃ (Fin r → Word k) :=
  Fintype.equivOfCardEq (by simp [pow_mul,Nat.mul_comm r k])

theorem Valid.labels {r u : ℕ} (h : Valid (r+u) b μ D) (A : Menu D) :
    PairTest (μ ∘ A.target) (r*(m-1)) (u*(m-1)) (1/(2:ℝ)^b) := by
  intro z w f g P
  let e := pieces r (m-1)
  let d := pieces u (m-1)
  let X := fun i : Fin r => A.sendX (fun x => e (f x) i)
  let Y := fun i : Fin u => A.sendY (fun y => d (g y) i)
  let F := Fin.append X Y
  let Q (v : Fin (r+u) → Word m) :=
    ∃ x y, (∀ i : Fin r, v (i.castAdd u) = A.symbol (e x i)) ∧
      (∀ i : Fin u, v (i.natAdd r) = A.symbol (d y i)) ∧ P (x,y)
  refine h.transfer (A.target z) (A.target w) F Q ?_ _ ?_
  · rintro v ⟨x,y,a,c,_⟩ i
    cases i using Fin.addCases with
    | left j => rw [a]; exact (A.distinct z _).symm
    | right j => rw [c]; exact (A.distinct z _).symm
  intro s
  have l (i : Fin r) : decodedList D F s (i.castAdd u) = A.symbol (e (f s.1) i) := by
    simp only [decodedList,F,Fin.append_left]
    exact Option.some.inj (A.left _)
  have a (i : Fin u) : decodedList D F s (i.natAdd r) = A.symbol (d (g s.2) i) := by
    simp only [decodedList,F,Fin.append_right]
    exact Option.some.inj (A.right _)
  constructor
  · rintro ⟨x,y,c,v,k⟩
    have hx : f s.1 = x := e.injective (funext fun i =>
      A.symbol.injective ((l i).symm.trans (c i)))
    have hy : g s.2 = y := d.injective (funext fun i =>
      A.symbol.injective ((a i).symm.trans (v i)))
    simpa only [hx,hy] using k
  exact fun p => ⟨_,_,l,a,p⟩

end PolylogExtractors.SplitState.Copies

end
