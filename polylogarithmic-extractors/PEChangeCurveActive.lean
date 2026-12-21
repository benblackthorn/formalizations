module

public import PEChangeCurveCrossings

public section
noncomputable section

open PolylogExtractors.Labels renaming chunk → fiber

/-! # The centered square for one name and one report -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def expense (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name) :=
  ∑ x ∈ q.candidates j, ∑ y, if q.matchesRow j β x y then |q.centered s x y| else 0

variable (p : q.Slots j s)

theorem unpack_expense (β : q.Reports j) :
    (∑ b, ∑ y, ∑ i, |term p i β b y|) = q.expense j β s := by
  have h := p.hash_sum (fun _ x => ∑ y, if q.matchesRow j β x y then |q.centered s x y| else 0)
  refine Eq.trans ?_ h
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases f : p.filled i b
  · simp [term,keep,f,abs_ite]
  simp [term,keep,f]

theorem Valid.at_cell (a : q.Valid w h v) (β : q.Reports j) (b : q.Bucket j s) (y : q.X) :
    (∑ i, term p i β b y)^2 ≤
      (q.t+1:ℝ)*(∑ i, |term p i β b y|) + ∑ k, ∑ i, Trial.product p i k β b y := by
  rw [sq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [sum_mul,← sub_le_iff_le_add,← sum_sub_distrib]
  exact a.cross p k β b y

theorem Valid.squares (a : q.Valid w h v) (β : q.Reports j) :
    (∑ b, ∑ y, (∑ i, term p i β b y)^2) ≤
      (q.t+1:ℝ)*q.expense j β s +
      (q.R:ℝ)^2 * (2*((Fintype.card (q.Bucket j s):ℝ)*Fintype.card q.X*
        Chart.error (2*q.t+1) q.S)) := by
  apply (sum_le_sum fun b _ => sum_le_sum fun y _ => a.at_cell p β b y).trans
  simp only [sum_add_distrib,← mul_sum,unpack_expense]
  apply add_le_add le_rfl
  have g := sum_le_sum (s:=univ) fun k _ =>
    sum_le_sum (s:=univ) fun i _ => a.product p i k β
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at g
  rw [sq,mul_assoc]
  apply le_trans _ g
  unfold box
  apply le_of_eq
  calc
    _ = ∑ b, ∑ k, ∑ y, ∑ i, Trial.product p i k β b y :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by
        rw [sum_comm (s:=univ) (f:=fun i b => ∑ y, Trial.product p i k β b y)]
        exact sum_congr rfl fun _ _ => sum_comm

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Summing the crossing price over the unique reported row -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem sum_rows (q : Trial) (y : q.X) (F : q.X → ℝ) :
    (∑ j : q.Label, ∑ β : q.Reports j, ∑ x ∈ q.candidates j,
      if q.matchesRow j β x y then F x else 0) = ∑ x, F x := by
  have l (j : q.Label) (β : q.Reports j) : (∑ x ∈ q.candidates j,
      if q.matchesRow j β x y then F x else 0) =
      ∑ x, if q.row x y = ⟨j,β⟩ then F x else 0 := by
    rw [← sum_filter]
    simp_rw [← q.in_row]
    rw [← sum_filter]
    congr 1
    ext
    simp
  simp_rw [l]
  rw [← Fintype.sum_sigma (fun z : q.Row =>
    ∑ x, if q.row x y = z then F x else 0),sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (q.row x y) (mem_univ _)]
  · simp
  exact fun a _ ha => ite_eq_right (Ne.symm ha)

theorem hit_sum (s : q.Name) : ∑ a, hit (fun x => x = a) s = 1 := by
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · simp [hit]
  exact fun a _ ha => by simp [hit,Ne.symm ha]

theorem prob_sum (q : Trial) : ∑ s, q.prob s = 1 := by
  unfold prob
  rw [← Avg.sum]
  exact (Avg.cong fun x => hit_sum (q:=q) (q.parse x)).trans (Avg.const 1)

theorem centered_bound (q : Trial) (x y : q.X) : ∑ s, |q.centered s x y| ≤ 2 := by
  have u (s : q.Name) :
      |q.centered s x y| ≤ hit (fun a => a = s) (q.actual x y) + q.prob s := by
    rw [centered,abs_le]
    have h := (hit_bound (fun a => a = s) (q.actual x y)).1
    have b := (q.prob_range s).1
    constructor <;> linarith
  apply (sum_le_sum fun s _ => u s).trans
  rw [sum_add_distrib,prob_sum]
  rw [hit_sum]
  norm_num

theorem expenses (q : Trial) :
    (∑ j : q.Label, ∑ β : q.Reports j, ∑ s, q.expense j β s) ≤
      Fintype.card q.X * (Fintype.card q.X * (2:ℝ)) := by
  let a (s : q.Name) (y : q.X) (j : q.Label) (β : q.Reports j) :=
    ∑ x ∈ q.candidates j, if q.matchesRow j β x y then |q.centered s x y| else 0
  have e (j : q.Label) (β : q.Reports j) :
      (∑ s, q.expense j β s) = ∑ z : q.Name × q.X, a z.1 z.2 j β := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [e]
  simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (q.Name × q.X)))]
  simp only [a,q.sum_rows,Fintype.sum_prod_type]
  rw [sum_comm]
  apply le_trans (b:=∑ _ : q.X, ∑ _ : q.X, (2:ℝ))
  · refine sum_le_sum fun y _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun x _ => q.centered_bound x y
  simp

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The actual row, with and without the name equation -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def population (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) :=
  (q.candidates j).filter fun x => q.matchesRow j β x y

@[expose] def N (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) : ℝ :=
  (q.population j β y).card

theorem row_count (q : Trial) (y : q.X) :
    (∑ j, ∑ β, q.N j β y) = Fintype.card q.X := by
  simpa only [N,population,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ] using
    q.sum_rows y (fun _ => 1)

theorem row_sum (q : Trial) :
    (∑ j, ∑ β, ∑ y, q.N j β y) = Fintype.card q.X*(Fintype.card q.X:ℝ) := by
  simp_rw [sum_comm (t:=(univ : Finset q.X))]
  simp [row_count]

@[expose] def pool (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) :=
  (q.population j β y).filter fun x => q.hash s x = c

@[expose] def first (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) :=
  (q.pool j β s y c).filter fun x => q.actual x y = s

@[expose] def W (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) : ℝ := (q.pool j β s y c).card

@[expose] def Z (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) : ℝ := (q.first j β s y c).card

@[expose] def Z' (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) (z : Word q.e) : ℝ :=
  ((q.first j β s y c).filter fun x => q.T.G (q.source x y) = z).card

theorem Z_sum (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) :
    (∑ s, ∑ c, q.Z j β s y c) = q.N j β y := by
  have t (s : q.Name) : (∑ c, q.Z j β s y c) =
      (((q.population j β y).filter (fun x => q.actual x y = s)).card:ℝ) := by
    unfold Z first pool
    rw [← Nat.cast_sum]
    congr 1
    refine Eq.trans ?_ (counts ((q.population j β y).filter (fun x => q.actual x y = s)) (q.hash s))
    refine sum_congr rfl fun c _ => ?_
    congr 1
    ext
    simp [fiber,and_assoc,and_comm ]
  simp_rw [t]
  simpa only [N,Nat.cast_sum,fiber] using congrArg (Nat.cast : ℕ → ℝ)
    (counts (q.population j β y) (fun x => q.actual x y))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Forgetting the subdivision in positive parts and absolute values -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Blocks

variable {X C : Type} [Fintype X] [Fintype C] {A : Finset X} {H : X → C} {R : ℕ}

omit [Fintype X] in
theorem collapse (f g : Column A H R → ℝ)
    (h : ∀ b, f b ≤ g b) :
    ∑ c, (∑ b, if b.1 = c then f b else 0) ≤ ∑ b, g b := by
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_eq_single_of_mem b.1 (mem_univ _),ite_eq_left rfl]
  · exact h b
  exact fun _ _ a => ite_eq_right a.symm

omit [Fintype X] in
theorem collapse_abs (f : Column A H R → ℝ) (g : C → ℝ)
    (e : ∀ c, g c = ∑ b, if b.1 = c then f b else 0) :
    ∑ c, |g c| ≤ ∑ b, |f b| := by
  apply le_trans _ (collapse (fun b => |f b|) _ (fun _ => le_rfl))
  refine sum_le_sum fun c _ => ?_
  rw [e]
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun b _ => by
    by_cases h : b.1 = c <;> simp [h])

omit [Fintype X] in
theorem collapse_pos (f : Column A H R → ℝ) (g : C → ℝ)
    (e : ∀ c, g c = ∑ b, if b.1 = c then f b else 0) :
    ∑ c, pos (g c) ≤ ∑ b, pos (f b) := by
  apply le_trans _ (collapse (fun b => pos (f b)) _ (fun _ => le_rfl))
  refine sum_le_sum fun c _ => ?_
  rw [e]
  apply max_le
  · refine sum_le_sum fun b _ => ?_
    by_cases h : b.1 = c
    · simp [h,pos]
    simp [h]
  exact sum_nonneg fun b _ => ite_nonneg (le_max_right _ _) le_rfl

end PolylogExtractors.ChangeCurve.Blocks

end

/-! ## Exact counts before and after forgetting the subdivision -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

variable (p : q.Slots j s)

theorem by_cell (β : q.Reports j) (y : q.X) (c : Word q.m) (F : q.X → ℝ) :
    (∑ x ∈ q.pool j β s y c, F x) =
    ∑ b : q.Bucket j s, if b.1 = c then
      ∑ i, if q.keep j s p β i b y then F (p.slot i b) else 0 else 0 := by
  have e := p.cell_sum c (fun x => if q.matchesRow j β x y then F x else 0)
  refine Eq.trans ?_ (e.symm.trans ?_)
  · rw [pool,population,sum_filter,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : q.matchesRow j β x y <;> by_cases b : q.hash s x = c <;> simp [a,b]
  refine sum_congr rfl fun b _ => ?_
  by_cases a : b.1 = c
  · simp only [a,ite_true]
    refine sum_congr rfl fun i _ => ?_
    by_cases t : p.filled i b <;> simp [keep,t]
  simp [a]

theorem centered_eq (β : q.Reports j) (y : q.X) (c : Word q.m) :
    q.Z j β s y c - q.prob s * q.W j β s y c =
    ∑ b : q.Bucket j s, if b.1 = c then ∑ i, term p i β b y else 0 := by
  refine Eq.trans ?_ (by_cell p β y c (fun x => q.centered s x y))
  simp only [centered,sum_sub_distrib,sum_const,nsmul_eq_mul,W,Z,first]
  rw [mul_comm (q.prob s)]
  congr 1
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases b : q.actual x y = s <;> simp [hit,b]

theorem center_size (β : q.Reports j) (y : q.X) :
    (∑ c, |q.Z j β s y c - q.prob s * q.W j β s y c|) ≤
    ∑ b, |∑ i, term p i β b y| :=
  collapse_abs _ _ (fun c => (centered_eq p β y c).trans (sum_congr rfl fun b _ => by
    by_cases u : b.1 = c <;> simp [u]))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The color count and the number of activated addresses -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem first_sum (p : q.Slots j s) (β : q.Reports j) (y : q.X) (c : Word q.m) (F : q.X → ℝ) :
    (∑ x ∈ q.first j β s y c, F x) =
    ∑ b : q.Bucket j s, if b.1 = c then
      ∑ i ∈ q.active j s p b y, if q.tones j (p.slot i b) y = β then F (p.slot i b) else 0
      else 0 := by
  rw [first,sum_filter,by_cell p]
  refine sum_congr rfl fun b _ => ?_
  by_cases eq : b.1 = c
  · simp only [eq,ite_true,active,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : p.filled i b
    · by_cases u : q.actual (p.slot i b) y = s <;> by_cases d : q.agrees j (p.slot i b) y <;>
        simp [u,d,keep,matchesRow,a]
    simp [keep,a]
  simp [eq]

@[expose] def used (q : Trial) (j : q.Label) (s : q.Name) (y : q.X) :=
  ∑ x ∈ q.candidates j, if q.agrees j x y ∧ q.actual x y = s then (1:ℝ) else 0

theorem used_eq (p : q.Slots j s) (y : q.X) :
    (∑ b, ((q.active j s p b y).card:ℝ)) = q.used j s y := by
  refine Eq.trans ?_ (p.hash_sum (fun _ x =>
    if q.agrees j x y ∧ q.actual x y = s then (1:ℝ) else 0))
  refine sum_congr rfl fun b _ => ?_
  rw [active,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  by_cases f : p.filled i b <;> simp [f]

theorem used_sum (q : Trial) :
    (∑ j, ∑ s, ∑ y, q.used j s y) = Fintype.card q.X*(Fintype.card q.X:ℝ) := by
  have e (j : q.Label) (y : q.X) :
      (∑ s, q.used j s y) = ∑ β, q.N j β y := by
    unfold used N population
    simp_rw [← sum_boole]
    rw [sum_comm,sum_comm (s:=(univ : Finset (q.Reports j)))]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : q.agrees j x y
    · simp only [h,matchesRow,true_and]
      rw [sum_eq_single_of_mem (q.actual x y) (mem_univ _),
        sum_eq_single_of_mem (q.tones j x y) (mem_univ _)]
      · simp
      · exact fun _ _ t => ite_eq_right t.symm
      exact fun _ _ t => ite_eq_right t.symm
    simp [h,matchesRow]
  refine Eq.trans ?_ q.row_sum
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,sum_comm (s:=(univ : Finset (q.Reports j)))]
  exact sum_congr rfl fun y _ => e j y

end PolylogExtractors.ChangeCurve.Trial

end
