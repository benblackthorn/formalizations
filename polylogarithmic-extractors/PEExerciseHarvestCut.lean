module

public import PEChangeCurveEasyAnd
import PETranscriptRectangle
import PEConsequences
import PEProofs

public section
noncomputable section

/-! # A balanced output bit and a joint first-bit predictor -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset

variable {n : ℕ}

/-- The word begins with a one. -/
@[expose] def high (x : Word n) := digit x 0 = 1

theorem balanced (h : 0 < n) : BalancedPredicate (high (n := n)) := by
  unfold BalancedPredicate
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_two]
  nth_rw 1 [← Avg.reindex (Equiv.addRight (1 : Word n))]
  rw [← Avg.add]
  refine (Avg.cong fun x => ?_).trans (Avg.const 1)
  change (if high (x+1) then (1:ℝ) else 0) + (if high x then 1 else 0) = 1
  simp only [high,digit,dite_eq_left h,Pi.add_apply,Pi.one_apply,add_eq_right]
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (x ⟨0,h⟩) with a | a <;> simp [a]

/-- Both inputs belong to the half with initial bit one. -/
@[expose] def rectangle (x y : Word n) : Prop := high x ∧ high y

theorem rectangle_low (n ρ : ℕ) : Low (fun x y : Word n => sign (rectangle x y)) ρ := by
  let T (x y : Word n) : Word 2 := ![digit x 0,digit y 0]
  have b : Allowed T 0 := by
    apply Proofs.rectangles n 2 T
    intro i
    refine ⟨{x | digit x 0 = i 0},{y | digit y 0 = i 1},fun x y => ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    rfl
  have a (x y : Word n) : T x y = 1 ↔ rectangle x y := by
    rw [funext_iff, Fin.forall_fin_two]
    rfl
  simpa only [a] using (b 1).mono (Nat.zero_le ρ)

end PolylogExtractors.Exercise.Applications

end

/-! ## A branching program with independent queries satisfies both strong conditions -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Cuts

open Cuts.Branch.Program

variable {n r : ℕ}

theorem strong {P : Branch.Program n r} (h : LinearIndependent F P.query) : P.IsStrong := by
  constructor
  · intro u v e
    apply h.disjoint_span_image
    refine Set.disjoint_left.mpr ?_
    intro w a b
    exact (not_lt_of_ge (path_le a.2)) (lt_of_lt_of_le e.lt (path_le b))
  intro v hv
  let S := P.ancestors v \ {v}
  have a : P.ancestors v = {v} ∪ S := by
    ext i
    by_cases b : i = v
    · subst i
      exact iff_of_true ⟨hv,.refl⟩ (Or.inl rfl)
    · simp [S,b]
  have d : Disjoint S (P.descendants v) := by
    refine Set.disjoint_left.mpr ?_
    intro w x y
    exact x.2 (le_antisymm (path_le x.1.2) (path_le y))
  have e : Submodule.span F {P.query v} ≤ P.future v := by
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact Submodule.subset_span ⟨v,.refl,rfl⟩
  rw [past,a,Set.image_union,Set.image_singleton,Submodule.span_union,
    sup_inf_assoc_of_le _ e,future,(h.disjoint_span_image d).eq_bot,sup_bot_eq]

end PolylogExtractors.Exercise.Applications

end

/-! ## An ordered program with a full-rank future at the root -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Cuts

open Cuts.Branch.Program

variable {n : ℕ}

/-- Continue past ones and answer the parity of the first zero position.
An all-ones input reaches the final accept sink. -/
@[expose] def chain (hn : 0 < n) : Branch.Program n n where
  root := .inl ⟨0,hn⟩
  query := (Pi.basisFun F (Fin n)).dualBasis
  branch i a := if a = 1 then
      if h : i.val+1 < n then .inl ⟨i.val+1,h⟩ else .inr 1
    else .inr i.val
  forward := by
    intro u a v e
    split_ifs at e
    · rw [← Sum.inl.inj e]
      exact Nat.lt_succ_self _

theorem chain_independent (hn : 0 < n) : LinearIndependent F (chain hn).query :=
  (Pi.basisFun F (Fin n)).dualBasis.linearIndependent

theorem crosses (hn : 0 < n) {k : ℕ} (b : k < n) : (chain hn).startsAbove k := by
  let P := chain hn
  let r : Fin n := ⟨0,hn⟩
  have path (j : ℕ) (u : j < n) : Relation.ReflTransGen P.Edge r ⟨j,u⟩ := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      apply (ih (by omega)).tail
      exact ⟨1, by simp [P,chain,show j+1 < n from u]⟩
  have e : P.descendants r = Set.univ := Set.eq_univ_of_forall fun i => path i.val i.isLt
  refine ⟨r,rfl,?_⟩
  change k < Module.finrank F (P.future r)
  rw [future,e,Set.image_univ,finrank_span_eq_card (chain_independent hn),Fintype.card_fin]
  exact b

end PolylogExtractors.Exercise.Applications

end

/-! ## A two-state source with a final parity check -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Cuts

/-- Add the emitted bit to the running parity modulo two. -/
@[expose] def nextState (v : State 1) (z : F) : State 1 :=
  ⟨((v.val : F)+z).val, ZMod.val_lt _⟩

/-- Emit a fair bit until time zero, then emit the accumulated parity. -/
@[expose] def fee (t : ℕ) (v : State 1) (z : F) : ℝ :=
  if t = 0 then (if (v.val : F) = z then 1 else 0) else 1/2

theorem fee_sum (t : ℕ) (v : State 1) : ∑ z, fee t v z = 1 := by
  by_cases h : t = 0
  · simp [fee,h]
  · norm_num [fee,h,F,ZMod.card]

/-- At positive times emit a fair bit and accumulate it. At time zero
emit the running parity, so the completed word has even parity. -/
@[expose] def parity (n : ℕ) : Machine n 1 where
  root := 0
  prob t v a := if a.1 = nextState v a.2 then fee t v a.2 else 0
  nn := fun _ _ _ => by unfold fee; split_ifs <;> norm_num
  norm := by
    intro t v
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [sum_ite_eq',mem_univ,↓reduceIte,fee_sum]

variable {n s t : ℕ}

theorem peel (M : Machine n s) (t : ℕ) (v : State s) (y : Word n) :
    M.suffix (t+1) v y = ∑ a, M.prob t v a *
      M.suffix t a.1 (y - Machine.emit t a.2) := by
  simp only [Machine.suffix, Machine.walk, eq_sub_iff_add_eq', add_comm]

theorem earlier (M : Machine n s) {j : Fin n} (h : j.val+t < n)
    (v : State s) (y : Word n) (b : y j ≠ 0) :
    M.suffix t v y = 0 := by
  induction t generalizing y v with
  | zero =>
    have e : (0:Word n) ≠ y := fun a => b (congrFun a.symm j)
    simp [Machine.suffix,Machine.walk,e]
  | succ t ih =>
    rw [peel]
    refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ (ih (by omega) _ _ ?_)
    simpa only [Pi.sub_apply,Machine.emit,ne_of_lt h,↓reduceIte,sub_zero] using b

end PolylogExtractors.Exercise.Applications

end

/-! ## The parity source loses at most one bit of entropy -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Cuts

variable {n t : ℕ}

theorem chosen {j : Fin n} (e : j.val+(t+1) = n) (v : State 1) (y : Word n) :
    (parity n).suffix (t+1) v y = fee t v (y j) *
      (parity n).suffix t (nextState v (y j)) (y - Machine.emit t (y j)) := by
  rw [peel,Fintype.sum_prod_type,sum_comm,sum_eq_single (y j)]
  · change (∑ a, (if a = nextState v (y j) then fee t v (y j) else 0) *
      (parity n).suffix t a (y - Machine.emit t (y j))) = _
    simp [ite_mul]
  · intro z _ b
    refine sum_eq_zero fun a _ =>
      mul_eq_zero_of_right _ (earlier _ (j := j) (by omega) _ _ ?_)
    simp [Machine.emit,e,sub_ne_zero.mpr b.symm]
  · simp

theorem point (h : t ≤ n) (v : State 1) (y : Word n) :
    (parity n).suffix t v y ≤ 1/(2:ℝ)^(t-1) := by
  induction t generalizing v y with
  | zero =>
    simp only [Machine.suffix, Machine.walk]
    split <;> norm_num
  | succ t ih =>
    let j : Fin n := ⟨n-(t+1),by omega⟩
    rw [chosen (j := j) (by change n-(t+1)+(t+1) = n; omega), Nat.add_sub_cancel]
    have a := ih (by omega) (nextState v (y j)) (y - Machine.emit t (y j))
    cases t with
    | zero =>
      exact (mul_le_of_le_one_left ((parity n).suffix_nn _ _ _) (by
        unfold fee
        split_ifs <;> norm_num)).trans a
    | succ t =>
      simp only [Nat.add_sub_cancel] at a
      rw [pow_succ]
      simp only [fee, Nat.succ_ne_zero, ↓reduceIte]
      refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
      ring

theorem parity_source (n : ℕ) : Source ((parity n).suffix n (parity n).root) (n-1) :=
  ⟨(parity n).suffix_nn _ _, (parity n).suffix_total _ _, point le_rfl _⟩

end PolylogExtractors.Exercise.Applications

end

/-! ## Entropy and program room at a common cut -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale Cuts

variable {n k l b : ℕ}

/-- The parity source has room for both entropy requirements and the stopping delays. -/
abbrev loaded (n k l b : ℕ) := k+l+2*delay n 1 b-1 ≤ n-1

theorem charge (h : loaded n k l b) :
    l < n ∧ n*2^(k+l+b+3) ≤ 2^n := by
  unfold loaded delay at h
  refine ⟨by omega,?_⟩
  apply le_trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) n))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem payable (h : loaded n k l b) :
    Source ((parity n).suffix n (parity n).root) (k+l+2*delay n 1 b-1) := by
  have a := parity_source n
  exact ⟨a.1,a.2.1, fun x => (a.2.2 x).trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ one_le_two h))⟩

theorem overhead {C : ℕ} (t : (4*C+20)*scale n ^ 6 ≤ n) :
    2*Harvest.Scale.cost C n + 2*delay n 1 (bits n) ≤ n := by
  have hn : 2 ≤ n := by
    have b : 1 ≤ scale n ^ 6 := Nat.pow_pos (ones n).1
    exact le_trans (show 2 ≤ 4*C+20 by omega)
      ((Nat.le_mul_of_pos_right _ b).trans t)
  have a := (bits_bounds hn).2.trans (ones n).2.2
  have d : Nat.clog 2 n ≤ scale n ^ 6 :=
    (Nat.clog_mono_right 2 (show n ≤ 2*n by omega)).trans
      ((Nat.le_add_left _ _).trans ((ones n).2.1.trans (ones n).2.2))
  have p : 1 ≤ scale n ^ 6 := Nat.pow_pos (ones n).1
  rw [Nat.add_mul, show 4*C*scale n^6 = 2*Harvest.Scale.cost C n by
    unfold Harvest.Scale.cost;ring] at t
  unfold delay
  omega

end PolylogExtractors.Exercise.Applications

end

/-! ## The actual stopped scores for a parity source and a chain of queries -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale Cuts

variable {n k l b m : ℕ}

/-- Indicator that the initial output bit agrees with the stopped parity. -/
@[expose] def matchState (v : Machine.View 1) (z : Word m) : ℝ :=
  if high z ↔ v.2.1.val = 1 then 1 else 0

/-- Indicator that the initial output bit equals the program answer. -/
@[expose] def matchRun (v : Branch.Program.View n) (z : Word m) : ℝ :=
  if high z ↔ v.2.2 = 1 then 1 else 0

/-- Bound first-bit predictions by the stopped parity and the first-zero query program. -/
@[expose] def Stopped (hn : 1 ≤ n) (k l b : ℕ) (f : Word n → Word m) :=
  let d := delay n 1 b
  let M := parity n
  let P := chain hn
  1 ≤ m ∧ BalancedPredicate (high (n := m)) ∧
  Source (M.suffix n M.root) (k+l+2*d-1) ∧
  M.stopped (l+d) (fun v x => gain matchState v (f x)) n M.root 0 ≤ 1/(2:ℝ)^(b+1) ∧
  P.IsStrong ∧ P.startsAbove l ∧ n*2^(k+l+b+3) ≤ 2^n ∧
  (∑ x, fair n x * gain matchRun (P.view l x) (f x)) ≤ 1/(2:ℝ)^(b+1) ∧
  |∑ x, fair n x * sign (P.run x = 1) * sign (high (f x))| ≤ 1/(2:ℝ)^b

theorem stopped (hn : 1 ≤ n) {f : Word n → Word m} (hm : 1 ≤ m)
    (g : Generator k l b f) (p : Predictor k l b f) (a : loaded n k l b) :
    Stopped hn k l b f := by
  have r := strong (chain_independent hn)
  obtain ⟨u,v⟩ := charge a
  have b₁ : BoundedTest (matchState (m := m)) :=
    fun _ _ => by unfold matchState; split <;> norm_num
  have b₂ : BoundedTest (matchRun (m := m) (n := n)) :=
    fun _ _ => by unfold matchRun; split <;> norm_num
  obtain ⟨t,z⟩ := p n (chain hn) r v
  exact ⟨hm,balanced hm,payable a,g 1 (parity n) (payable a) _ b₁,
    r,crosses hn u,v,t _ b₂,z high (balanced hm)⟩

end PolylogExtractors.Exercise.Applications

end

/-! ## A common program for both cut experiments -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale

variable {A C : ℕ}

/-- Pair evaluators indexed by admissible cases, with output length `k₁ − (2b + 2)`. -/
abbrev Code (A C : ℕ) :=
  (i : ViewCases A C) → Word i.val.n × Word i.val.n →
    Word (i.val.k₁ - (2*i.val.b+2))

/-- One register program evaluates the entire family from parameters and both words. -/
@[expose] def Uniform (g : Code A C) : Prop :=
  Program (fun z : Calls (fun i : ViewCases A C => i.val.n) => z.1.val.n)
    (fun z => registers (z.1.val.args ++ [z.1.val.b] ++ [number z.2.1,number z.2.2]))
    (fun z => number (g z.1 z.2))

/-- An admissible case meets `loaded` and both parity and query bounds in `Stopped` with the
second input zero. -/
@[expose] def AppliedCut (g : Code A C) (n k l b : ℕ) : Prop :=
  ∃ a : Admit A C (view n k l b), loaded n k l b ∧
    Stopped a.1 k l b (fun x => g ⟨view n k l b,a⟩ (x,0))

theorem deploy (v : Views A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ g : Code A C, Uniform g ∧
      ∀ n k l b : ℕ, Admit A C (view n k l b) → loaded n k l b →
        AppliedCut g n k l b := by
  obtain ⟨C,c,h,g,u,p⟩ := v
  refine ⟨C,c,g,p,?_⟩
  intro n k l b a t
  let i : ViewCases A C := ⟨view n k l b,a⟩
  have r : 2*b+3 ≤ k := h i
  obtain ⟨z,w⟩ := u i
  exact ⟨a,t,stopped a.1 (show 1 ≤ k - (2*b+2) by omega) z w t⟩

end PolylogExtractors.Exercise.Applications

end

/-! ## One dimension and one program simultaneously realize all three cut regimes -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale

/-- Simultaneous bounds for near-full output, the program size estimate and exponentially small
error. -/
@[expose] def Windows {A C : ℕ} (g : Code A C) (n q v : ℕ) : Prop :=
  let l := Harvest.Scale.cost C n
  let b := bits n
  let d := delay n 1 b
  let k := n-1+1-2*d-l
  (l ≤ k ∧ k+l+2*d-1 = n-1 ∧ n-1 ≤ (k-(2*b+2))+2+(2*C+13)*scale n ^ 6 ∧
    AppliedCut g n k l b) ∧
  (n ≤ 2^(n-2*l-b-3) ∧ 2^(n-2*l-b-3)*2^(l+l+b+3) ≤ 2^n ∧ AppliedCut g n l l b) ∧
  (128 ≤ n/v ∧ n/v ≤ n/q-(2*(n/v)+2) ∧ AppliedCut g n (n/q) (n/q) (n/v))

private theorem cut_applied_from (allViews : Paper.cut) (small : Paper.space)
    (branch : Paper.programs) (constant : Paper.rate) :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ g : Code A C, Uniform g ∧
      ∃ n q v : ℕ, 2^128 ≤ n ∧ 1 ≤ q ∧ 1 ≤ v ∧ Windows g n q v := by
  obtain ⟨A,a,z⟩ := allViews
  obtain ⟨C,c,g,u,used⟩ := deploy z
  obtain ⟨p,j⟩ := branch.2 A c
  obtain ⟨q,v,r,hq,hv,w⟩ := constant.2 A c (show 1 ≤ 2 by decide)
  obtain ⟨t,_,h⟩ := eventual (4*C+20) 6
  let n := 2^128 + 128*v + p + r + t
  have b : 2^128 ≤ n := by unfold n; omega
  have hn : 2 ≤ n := by omega
  have d := overhead (h n (by unfold n; omega))
  have e : Harvest.Scale.cost C n ≤ n-1+1-2*delay n 1 (bits n)-Harvest.Scale.cost C n := by omega
  obtain ⟨s,f,l⟩ := small.2 (s := 1) A c hn (show n-1 ≤ n by omega) e
  obtain ⟨m,o⟩ := j n (by unfold n; omega)
  obtain ⟨i,y,x⟩ := w n 1 (n-1) (by unfold n; omega) (by omega)
  have k : n ≤ 2^(n-2*Harvest.Scale.cost C n-bits n-3) :=
    (Nat.le_pow_clog (by decide : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by decide) (by unfold delay at d; omega))
  refine ⟨A,C,a,c,g,u,n,q,v,b,hq,hv,⟨e,f,l,used _ _ _ _ s f.le⟩,
    ⟨k,o,used _ _ _ _ m (by unfold loaded;omega)⟩,?_,x,used _ _ _ _ i y⟩
  exact (Nat.le_div_iff_mul_le hv).mpr (by unfold n; omega)

/-- The one-bit parity source has entropy n−1. Its surplus n−3 is at least
half of n, so the linear-rate bound gives at least 128 output bits. -/
theorem cut_applied :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ g : Code A C, Uniform g ∧
      ∃ n q v : ℕ, 2^128 ≤ n ∧ 1 ≤ q ∧ 1 ≤ v ∧ Windows g n q v :=
  cut_applied_from Results.cut Results.space Results.programs Results.rate

private theorem half_cut_from (allViews : Paper.cut) (small : Paper.space)
    (branch : Paper.programs) (constant : Paper.rate) :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ g : Code A C, Uniform g ∧
      ∃ n q v : ℕ, 4096 ≤ n ∧ 1 ≤ q ∧ 1 ≤ v ∧
        let l := Harvest.Scale.cost C n
        let b := bits n
        let k := n-1+1-2*delay n 1 b-l
        AppliedCut g n k l b ∧ AppliedCut g n l l b ∧
        256 ≤ n/v ∧ n/q+n/q+2*delay n 1 (n/v)-1 ≤ n/2 ∧ AppliedCut g n (n/q) (n/q) (n/v) := by
  obtain ⟨A,a,z⟩ := allViews
  obtain ⟨C,c,g,u,used⟩ := deploy z
  obtain ⟨p,j⟩ := @branch.2 C A c
  obtain ⟨q,v,r,hq,hv,w⟩ := @constant.2 A C 3 c (by decide)
  obtain ⟨t,_,h⟩ := eventual (4*C+20) 6
  let n := 4096 + 256*v + p + r + t
  have b : 4096 ≤ n := by unfold n; omega
  have hn : 2 ≤ n := by omega
  have d := overhead (h n (by unfold n; omega))
  have e : Harvest.Scale.cost C n ≤ n-1+1-2*delay n 1 (bits n)-Harvest.Scale.cost C n := by omega
  obtain ⟨s,f,_⟩ := @small.2 C n 1 (n-1) A c hn (by omega) e
  obtain ⟨m,_⟩ := j n (by unfold n; omega)
  obtain ⟨i,y,_⟩ := w n 1 (n/2) (by unfold n; omega) (by omega)
  exact ⟨A,C,a,c,g,u,n,q,v,b,hq,hv,used _ _ _ _ s f.le,used _ _ _ _ m (by unfold loaded; omega),
    (Nat.le_div_iff_mul_le hv).mpr (by unfold n; omega),y,used _ _ _ _ i (y.trans (by omega))⟩

/-- One program serves all three windows. In the last window the entropy
budget is n/2 and the error exponent n/v is at least 256. -/
theorem half_cut :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ g : Code A C, Uniform g ∧
      ∃ n q v : ℕ, 4096 ≤ n ∧ 1 ≤ q ∧ 1 ≤ v ∧
        let l := Harvest.Scale.cost C n
        let b := bits n
        let k := n-1+1-2*delay n 1 b-l
        AppliedCut g n k l b ∧ AppliedCut g n l l b ∧
        256 ≤ n/v ∧ n/q+n/q+2*delay n 1 (n/v)-1 ≤ n/2 ∧ AppliedCut g n (n/q) (n/q) (n/v) :=
  half_cut_from Verified.cut Verified.space Verified.programs Verified.rate

end PolylogExtractors.Exercise.Applications

end
