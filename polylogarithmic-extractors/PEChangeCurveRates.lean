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

/-- Sum of absolute centered name indicators over all pairs producing the specified row. -/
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

/-- First indices producing the prescribed label and report colors with second index `y`. -/
@[expose] def population (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) :=
  (q.candidates j).filter fun x => q.matchesRow j β x y

/-- Number of first indices in the specified row for fixed `y`. -/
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

/-- Row members with hash value `c` under the proposed name `s`. -/
@[expose] def pool (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) :=
  (q.population j β y).filter fun x => q.hash s x = c

/-- Members of the hash fiber whose actual original name is `s`. -/
@[expose] def first (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) :=
  (q.pool j β s y c).filter fun x => q.actual x y = s

/-- Size of the row’s hash fiber before imposing the original name. -/
@[expose] def W (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) : ℝ := (q.pool j β s y c).card

/-- Count in the row with actual name `s` and hash `c`. -/
@[expose] def Z (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) : ℝ := (q.first j β s y c).card

/-- Count with the specified original color as well as name and hash. -/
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

/-- Count for label `j`, original name `s` and second index `y` before testing colors. -/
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

/-! # Summing a color shortfall without disclosing the block -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

variable (p : q.Slots j s) (β : q.Reports j)

theorem count_at (y : q.X) (c : Word q.m) :
    q.Z j β s y c = ∑ b : q.Bucket j s,
      if b.1 = c then (q.family j s p β).count b y else 0 := by
  have g := first_sum p β y c (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at g
  refine g.trans (sum_congr rfl fun b _ => ?_)
  by_cases e : b.1 = c
  · simp only [e,ite_true,Color.Batch.count,Color.number]
    refine sum_congr rfl fun i _ => ?_
    have t : (q.family j s p β).reports b y i ↔ q.tones j (p.slot i b) y = β := Iff.rfl
    by_cases u : q.tones j (p.slot i b) y = β <;> simp [hit,t,u]
  simp [e]

theorem total_at (y : q.X) :
    (∑ b, (q.family j s p β).count b y) = ∑ c, q.Z j β s y c := by
  simp_rw [count_at p]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single_of_mem b.1 (mem_univ _)]
  · simp
  exact fun _ _ t => ite_eq_right t.symm

theorem deficit_at (θ : ℝ) (y : q.X) (z : Word q.e) :
    (∑ c, pos (θ*(q.Z j β s y c * Color.atom q.e) - q.Z' j β s y c z)) ≤
      ∑ b, (q.family j s p β).margin θ z b y := by
  unfold Color.Batch.margin
  apply collapse_pos
  intro c
  have g := first_sum p β y c (fun x => if q.T.G (q.source x y) = z then 1 else 0)
  rw [count_at p,Z',← sum_boole,g,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases e : b.1 = c
  · simp only [e,ite_true]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have t : (q.family j s p β).reports b y i ↔ q.tones j (p.slot i b) y = β := Iff.rfl
    have a : (q.family j s p β).colors b y i = q.T.G (q.source (p.slot i b) y) := rfl
    by_cases u : q.tones j (p.slot i b) y = β <;> simp [hit,t,a,u]
  simp [e]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## An explicit allowance per subcell for the second seed -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Number of possible indices for each source, measured as a real. -/
@[expose] def K (q : Trial) := (Fintype.card q.X:ℝ)
/-- Number of possible colors of a single argument. -/
@[expose] def E (q : Trial) := (2:ℝ)^q.e
/-- Number of hash outputs available under each name. -/
@[expose] def C (q : Trial) := (2:ℝ)^q.m
/-- Number of name and hash pairs before attaching colors. -/
@[expose] def M (q : Trial) := (q.D:ℝ)*q.C
/-- Number of bucket and second-index pairs at fixed label and name. -/
@[expose] def volume (q : Trial) (j : q.Label) (s : q.Name) :=
  (Fintype.card (q.Bucket j s):ℝ) * q.K
/-- Number of pairs realizing the label and original name, regardless of color. -/
@[expose] def load (q : Trial) (j : q.Label) (s : q.Name) := ∑ y, q.used j s y
/-- Error allowance for comparing one color across all group tests of width `w`. -/
@[expose] def colorFee (q : Trial) (w : ℕ) :=
  (q.R+1:ℝ)^(w+1)*((w:ℝ)*(2*q.T.ε))
/-- Number of input pairs yielding this complete row and original name. -/
@[expose] def solid (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name) :=
  ∑ y, ∑ c, q.Z j β s y c

theorem weight_sum (p : q.Slots j s) (β : q.Reports j) (w : ℕ) :
    box univ univ ((q.family j s p β).weight w) =
      q.volume j s + q.load j s / w := by
  unfold box volume K load
  rw [sum_comm]
  have a (y : q.X) : (∑ b, (q.family j s p β).weight w b y) =
      (Fintype.card (q.Bucket j s):ℝ) + q.used j s y/w := by
    change (∑ b, (1 + ((q.active j s p b y).card:ℝ)/w)) = _
    rw [sum_add_distrib,← sum_div,used_eq,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp_rw [a]
  rw [sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem solid_sum (p : q.Slots j s) (β : q.Reports j) :
    box univ univ ((q.family j s p β).count) = q.solid j β s := by
  rw [box,sum_comm]
  exact sum_congr rfl fun y _ => total_at p β y

theorem price_sum (p : q.Slots j s) (β : q.Reports j) (w : ℕ) (a b : ℝ) :
    box univ univ (fun x y => (q.family j s p β).weight w x y*a +
      b*((q.family j s p β).count x y * Color.atom q.e)) =
      (q.volume j s + q.load j s / w)*a + b*(q.solid j β s * Color.atom q.e) := by
  rw [← weight_sum p β w,← solid_sum p β]
  simp only [box,sum_add_distrib,← sum_mul,← mul_sum]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A bound for all honest colors conditional on a report list -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Positive deficit of a color relative to `θ` times its cell’s uniform share. -/
@[expose] def shortfall (q : Trial) (θ : ℝ) (j : q.Label) (β : q.Reports j)
    (s : q.Name) (y : q.X) (c : Word q.m) (z : Word q.e) :=
  pos (θ*(q.Z j β s y c * Color.atom q.e) - q.Z' j β s y c z)

theorem Valid.per_color (g : q.Valid w h v) (u : q.clear j s)
    (β : q.Reports j) (θ a b : ℝ) (z : Word q.e)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) (ha : 0 ≤ a) :
    (∑ y, ∑ c, q.shortfall θ j β s y c z) ≤
      (q.volume j s + q.load j s / w)*a + b*(q.solid j β s * Color.atom q.e)
      + q.volume j s*q.colorFee w := by
  obtain ⟨p⟩ := g.packed j s
  have : Nonempty (q.Bucket j s) := Fintype.card_pos_iff.mp ((by positivity :
    0 < 2^(Chart.space (2*q.t+1) q.S q.T)).trans_le (g.enough j s))
  have r := (g.family u p β).total θ a b z support g.group ha
  rw [price_sum,card_univ,card_univ,Fintype.card_fin,box,sum_comm] at r
  refine (sum_le_sum fun y _ => deficit_at p β θ y z).trans (r.trans_eq ?_)
  unfold colorFee volume K
  ring

theorem Valid.all_colors (g : q.Valid w h v) (u : q.clear j s)
    (β : q.Reports j) (θ a b : ℝ)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) (ha : 0 ≤ a) :
    (∑ y, ∑ c, ∑ z, q.shortfall θ j β s y c z) ≤
      b*q.solid j β s + q.volume j s*(q.E*(a+q.colorFee w)) + q.load j s*(q.E*a/w) := by
  have r := sum_le_sum (s:=univ) fun z _ => g.per_color u β θ a b z support ha
  rw [sum_const,nsmul_eq_mul,card_univ] at r
  simp_rw [sum_comm (t:=(univ : Finset (Word q.e)))]
  refine r.trans_eq ?_
  simp only [E,Color.atom,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
    Nat.cast_ofNat]
  have m : (2:ℝ)^q.e ≠ 0 := by positivity
  have n : (w:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast g.group)
  field_simp
  ring

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The total cost of the centered first-name comparison -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Young's inequality with a free parameter lets the cells be added separately. -/
theorem price_abs (x : ℝ) {ε : ℝ} (u : 0 < ε) :
    |x| ≤ 1/ε + ε*x^2 := by
  have b := sq_nonneg (ε*|x|-1)
  rw [sub_sq,mul_pow,sq_abs] at b
  field_simp
  nlinarith only [b,mul_nonneg u.le (abs_nonneg x)]

/-- Allowance per bucket and second index from the centered second moment bound. -/
@[expose] def centerFee (q : Trial) (ε : ℝ) :=
  1/ε + ε*((q.R:ℝ)^2*(2*Chart.error (2*q.t+1) q.S))

/-- Total absolute deviation of name counts from the reference probabilities times hash counts. -/
@[expose] def discrepancy (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name) :=
  ∑ y, ∑ c, |q.Z j β s y c - q.prob s * q.W j β s y c|

theorem Valid.center (a : q.Valid w h v) {ε : ℝ} (u : 0 < ε)
    (j : q.Label) (β : q.Reports j) (s : q.Name) :
    q.discrepancy j β s ≤
      ε*(q.t+1:ℝ)*q.expense j β s +
      Fintype.card (q.Bucket j s)*Fintype.card q.X*q.centerFee ε := by
  obtain ⟨p⟩ := a.packed j s
  apply (sum_le_sum fun y _ => center_size p β y).trans
  rw [sum_comm]
  apply (sum_le_sum fun b _ => sum_le_sum fun y _ => price_abs
    (∑ i, term p i β b y) u).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.squares p β) u.le)).trans
  unfold centerFee
  exact le_of_eq (by ring)

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Reversing the proportional threshold and accounting for coincident names -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem name_pos (q : Trial) : 0 < q.D := Nat.zero_lt_of_lt (q.parse 0).isLt
theorem M_pos (q : Trial) : 0 < q.M := by
  have := q.name_pos
  unfold M C
  positivity
theorem N_nn (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) :
    0 ≤ q.N j β y := Nat.cast_nonneg _

/-- Positive shortfall below `θ` times the row’s uniform share for one output triple. -/
@[expose] def ordinary (q : Trial) (θ : ℝ) (j : q.Label) (β : q.Reports j)
    (s : q.Name) (y : q.X) (c : Word q.m) (z : Word q.e) :=
  pos (θ*(q.N j β y/q.M * Color.atom q.e) - q.Z' j β s y c z)

/-- Positive shortfall of the reference count `prob s * W` below the uniform cell target. -/
@[expose] def drift (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) :=
  pos (q.N j β y/q.M - q.prob s*q.W j β s y c)

theorem raised {θ X W Z A T : ℝ} (p : 0 ≤ θ) (h : θ ≤ 1) (t : 0 ≤ T) :
    pos (θ*(X*T)-A) ≤ pos (θ*(Z*T)-A) + (pos (X-W)+|Z-W|)*T := by
  have m : θ*(X-Z) ≤ pos (X-W)+|Z-W| := by
    have d : X-Z ≤ pos (X-W)+|Z-W| := by
      linarith only [neg_le_abs (Z-W),show X-W ≤ pos (X-W) from le_max_left _ _]
    exact (mul_le_mul_of_nonneg_left d p).trans
      (mul_le_of_le_one_left (add_nonneg (le_max_right _ _) (abs_nonneg _)) h)
  refine max_le ?_ (add_nonneg (le_max_right _ _)
    (mul_nonneg (add_nonneg (le_max_right _ _) (abs_nonneg _)) t))
  linarith only [mul_le_mul_of_nonneg_right m t,
    show θ*(Z*T)-A ≤ pos (θ*(Z*T)-A) from le_max_left _ _]

theorem colors_total (q : Trial) (u : ℝ) :
    (∑ _ : Word q.e, u*Color.atom q.e) = u := by
  simp only [Color.atom,sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem raised_total (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    {θ : ℝ} (p : 0 ≤ θ) (h : θ ≤ 1) :
    (∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z) ≤
      (∑ y, ∑ c, ∑ z, q.shortfall θ j β s y c z) +
      ((∑ y, ∑ c, q.drift j β s y c) + q.discrepancy j β s) := by
  simp only [discrepancy,← sum_add_distrib]
  refine sum_le_sum fun y _ => sum_le_sum fun c _ => ?_
  rw [← q.colors_total (q.drift _ _ _ _ _ + _),← sum_add_distrib]
  exact sum_le_sum fun z _ => raised p h (Color.atom_pos _).le

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Only the listed names can prevent a color comparison -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Total input pairs yielding the prescribed label and report colors. -/
@[expose] def paid (q : Trial) (j : q.Label) (β : q.Reports j) := ∑ y, q.N j β y
/-- Original names excluded by equality with at least one reported name. -/
@[expose] def blocked (q : Trial) (j : q.Label) := univ.filter fun s => ¬q.clear j s

theorem blocked_count (q : Trial) (j : q.Label) : (q.blocked j).card ≤ q.t := by
  let f : q.Sites j → q.Name := fun i => (q.entry j i).1
  have a : q.blocked j ⊆ univ.image f := by
    intro r u
    obtain ⟨i,h⟩ := not_forall.mp (mem_filter.mp u).2
    exact mem_image.mpr ⟨i,mem_univ _,(not_not.mp h).symm⟩
  exact (card_le_card a).trans (card_image_le.trans (card_univ.le.trans (q.sites j)))

theorem paid_nn (q : Trial) (j : q.Label) (β : q.Reports j) :
    0 ≤ q.paid j β := sum_nonneg fun y _ => q.N_nn j β y

theorem unavoidable (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    {θ : ℝ} (h : θ ≤ 1) :
    (∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z) ≤ q.paid j β/q.D := by
  rw [paid,sum_div]
  refine sum_le_sum fun y _ => ?_
  have t := div_nonneg (q.N_nn j β y) q.M_pos.le
  have l (c : Word q.m) (z : Word q.e) :
      q.ordinary θ j β s y c z ≤ (q.N j β y/q.M)*Color.atom q.e := by
    have u := mul_nonneg t (Color.atom_pos q.e).le
    exact max_le ((sub_le_self _ (show 0 ≤ q.Z' j β s y c z from Nat.cast_nonneg _)).trans
      (mul_le_of_le_one_left u h)) u
  refine (sum_le_sum fun c _ => sum_le_sum fun z _ => l c z).trans_eq ?_
  simp only [Color.atom,sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,M,C,Nat.cast_pow,Nat.cast_ofNat]
  have := q.name_pos
  field_simp

theorem blocked_total (q : Trial) (j : q.Label) (β : q.Reports j) :
    (∑ s, if q.clear j s then 0 else q.paid j β/q.D) ≤
      (q.t:ℝ)/q.D*q.paid j β := by
  have e : (∑ s, if q.clear j s then 0 else q.paid j β/q.D) =
      ∑ _ ∈ q.blocked j, q.paid j β/q.D := by
    rw [blocked,sum_filter]
    exact sum_congr rfl fun s _ => by by_cases u : q.clear j s <;> simp [u]
  rw [e,sum_const,nsmul_eq_mul,div_mul_eq_mul_div,mul_div_assoc (q.t:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast q.blocked_count j)
    (div_nonneg (q.paid_nn _ _) (Nat.cast_nonneg _))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A linear read on the selected first-name alphabet -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

open PolylogExtractors.Experiment (deviation deviation_nn full_deviation)

/-- Distinct seeds of a strong linear extractor realize the named hashes, with `2^d ≤ q.E*q.D`
and `q.prob s ≥ (1-1/2^u)/q.D`. -/
structure Reader (q : Trial) (d k u : ℕ) : Prop where
  family : ∃ (H : Word d → Word q.n → Word q.m) (f : q.Name → Word d),
    Strong H k u ∧ Function.Injective f ∧ ∀ s, H (f s) = q.H s
  size : (2:ℝ)^d ≤ q.E*q.D
  lower : ∀ s : q.Name, (1-1/(2:ℝ)^u)/q.D ≤ q.prob s

variable {d k u : ℕ}

theorem Reader.restricted (r : q.Reader d k u) (a : Function.Injective q.l)
    (p : q.X → ℝ) (b : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (l : (2:ℝ)^k ≤ ∑ x, p x) :
    (∑ s, (1/q.D:ℝ) * deviation p (q.hash s)) ≤ q.E*(2*(1/(2:ℝ)^u)*(∑ x, p x)) := by
  obtain ⟨H,f,h,i,e⟩ := r.family
  have c := q.name_pos
  have t : (1/q.D:ℝ) ≤ q.E*(1/2^d) := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact r.size
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (full_deviation q.l a h b l)
    (by unfold E; positivity))
  rw [mul_sum]
  refine sum_le_sum_of_injOn f i.injOn (subset_univ _) (fun s _ => ?_) (fun s _ _ => ?_)
  · rw [e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right t (deviation_nn _ _)
  exact mul_nonneg (by unfold E; positivity) (mul_nonneg (by positivity) (deviation_nn _ _))

theorem Reader.active (r : q.Reader d k u) (a : Function.Injective q.l)
    (β : q.Reports j) (y : q.X) (l : (2:ℝ)^k ≤ q.N j β y) :
    (∑ s, (1/q.D:ℝ) * ∑ c, |q.W j β s y c - q.N j β y/q.C|) ≤
      q.E*(2*(1/(2:ℝ)^u)*q.N j β y) := by
  let p := fun x => if x ∈ q.population j β y then (1:ℝ) else 0
  have b (x) : 0 ≤ p x ∧ p x ≤ 1 := by unfold p; split <;> simp
  have t : (∑ x, p x) = q.N j β y := by simp [p,N]
  have g := r.restricted a p b (l.trans_eq t.symm)
  rw [t] at g
  refine le_trans ?_ g
  refine sum_le_sum fun s _ => le_of_eq ?_
  rw [deviation,t]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  have e : marginalLaw p (q.hash s) c = q.W j β s y c := by
    rw [marginalLaw,W,pool,← sum_boole]
    conv_rhs => rw [← univ_inter (q.population j β y),← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases d : x ∈ q.population j β y <;> by_cases f : q.hash s x = c <;> simp [p,d,f]
  rw [e]
  rfl

end PolylogExtractors.ChangeCurve.Trial

end

/-! # Fresh-name discrepancy at every fixed row -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem drift_cap (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) : q.drift j β s y c ≤ q.N j β y/q.M :=
  max_le (sub_le_self _ (mul_nonneg (q.prob_range _).1 (Nat.cast_nonneg _)))
    (div_nonneg (q.N_nn _ _ _) q.M_pos.le)

theorem repeated (q : Trial) (x : ℝ) :
    (∑ _ : q.Name, ∑ _ : Word q.m, x/q.M) = x := by
  simp only [sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin,Name,
    ZMod.card,M,C,Nat.cast_pow,Nat.cast_ofNat]
  have := q.name_pos
  field_simp

variable {d k u : ℕ}

theorem Reader.drift_one (r : q.Reader d k u) (β : q.Reports j) (s : q.Name) (y : q.X)
    (c : Word q.m) :
    q.drift j β s y c ≤ (1/2^u*q.N j β y)/q.M +
      1/q.D*|q.W j β s y c - q.N j β y/q.C| := by
  have a : 0 < (q.D:ℝ) := by exact_mod_cast q.name_pos
  have b : 0 < q.C := by unfold C; positivity
  have m := q.M_pos
  have n := q.N_nn j β y
  have l : (1:ℝ)/2^u ≤ 1 := one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans (by norm_num)
  have h := div_nonneg (sub_nonneg.mpr l) a.le
  have g := mul_le_mul_of_nonneg_left (neg_le_abs (q.W j β s y c-q.N j β y/q.C)) h
  have i := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_self (1:ℝ) (by positivity : (0:ℝ) ≤ 1/2^u)) a.le)
    (abs_nonneg (q.W j β s y c-q.N j β y/q.C))
  have e : q.N j β y/q.M = (1/2^u*q.N j β y)/q.M +
      (1-1/2^u)/q.D*(q.N j β y/q.C) := by
    rw [M]
    field_simp
    ring
  have t := mul_le_mul_of_nonneg_right (r.lower s)
    (show 0 ≤ q.W j β s y c from Nat.cast_nonneg _)
  exact max_le (by linarith only [e,t,g,i]) (by positivity)

theorem Reader.drift_all (r : q.Reader d k u) (a : Function.Injective q.l)
    (β : q.Reports j) (y : q.X) :
    (∑ s, ∑ c, q.drift j β s y c) ≤
      (1+2*q.E)*(1/2^u)*q.N j β y + 2^k := by
  rcases le_total ((2:ℝ)^k) (q.N j β y) with l|l
  · have m := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=univ)
      fun c _ => r.drift_one β s y c
    simp only [sum_add_distrib] at m
    rw [repeated] at m
    have t := r.active a β y l
    simp only [mul_sum] at t
    linarith only [m,t,show 0 ≤ (2:ℝ)^k by positivity]
  have p := q.N_nn j β y
  have o : 0 < q.E := by unfold E; positivity
  exact (sum_le_sum fun s _ => sum_le_sum fun c _ => q.drift_cap j β s y c).trans
    ((q.repeated _).le.trans (l.trans (le_add_of_nonneg_left (by positivity))))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## All contributions of a fixed name and a fixed reported row -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Cost per bucket and second index combining the color and centering allowances. -/
@[expose] def rent (q : Trial) (w : ℕ) (a ε : ℝ) :=
  q.E*(a+q.colorFee w) + q.centerFee ε

theorem base_nn (q : Trial) :
    0 ≤ q.K ∧ 0 ≤ q.E ∧ 0 ≤ q.C := by
      unfold K E C; exact ⟨by positivity,by positivity,by positivity⟩

theorem load_nn (q : Trial) (j : q.Label) (s : q.Name) : 0 ≤ q.load j s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

theorem rent_nn (q : Trial) (w : ℕ) {a ε : ℝ} (x : 0 ≤ a) (y : 0 < ε) :
    0 ≤ q.rent w a ε := by
  have r := Chart.factor_pos (2*q.t+1)
  have m := q.T.pos
  have n := q.S.pos
  unfold rent colorFee centerFee E Chart.error
  positivity

variable {θ a b ε : ℝ}

theorem Valid.byName (g : q.Valid w h v) (s : q.Name) (β : q.Reports j)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : 0 < ε)
    (line : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) :
    (∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z) ≤
      b*q.solid j β s + ε*(q.t+1:ℝ)*q.expense j β s + (∑ y, ∑ c, q.drift j β s y c) +
      (if q.clear j s then 0 else q.paid j β/q.D) +
      (q.volume j s*q.rent w a ε + q.load j s*(q.E*a/w)) := by
  by_cases l : q.clear j s
  · rw [ite_eq_left l,rent]
    have m := g.all_colors l β θ a b line ha
    have d := q.raised_total j β s lo hi
    have c : q.discrepancy j β s ≤ ε*(q.t+1:ℝ)*q.expense j β s + q.volume j s*q.centerFee ε :=
      g.center u j β s
    linarith only [m,d,c]
  rw [ite_eq_right l]
  apply (q.unavoidable j β s hi).trans
  apply le_add_of_le_of_nonneg (le_add_of_nonneg_left _)
  · have x := q.rent_nn w ha u
    have y := q.load_nn j s
    obtain ⟨k,e,_⟩ := q.base_nn
    unfold volume
    positivity
  exact add_nonneg (add_nonneg (mul_nonneg hb (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Nat.cast_nonneg _)) (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))) (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => le_max_right _ _)

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Summing at a fixed report -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Coefficient of row size covering the affine slope, hash error and blocked names. -/
@[expose] def countPrice (q : Trial) (u : ℕ) (b : ℝ) :=
  b + ((1+2*q.E)*(1/2^u)+(q.t:ℝ)/q.D)

/-- Allowance for small populations, bucket counts and active candidates at one label. -/
@[expose] def blockPrice (q : Trial) (w k : ℕ) (a ε : ℝ) (j : q.Label) :=
  q.K * 2^k + ∑ s, (q.volume j s*q.rent w a ε + q.load j s*(q.E*a/w))

/-- Total shortfall over second indices and output triples for a single row. -/
@[expose] def due (q : Trial) (θ : ℝ) (j : q.Label) (β : q.Reports j) :=
  ∑ s, ∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z

theorem all_solid (q : Trial) (j : q.Label) (β : q.Reports j) :
    ∑ s, q.solid j β s = q.paid j β := by
  unfold solid
  rw [sum_comm]
  exact sum_congr rfl fun y _ => q.Z_sum j β y

variable {θ a b ε : ℝ} {d k u : ℕ}

theorem Valid.row_price (g : q.Valid w h v) (r : q.Reader d k u)
    (j : q.Label) (β : q.Reports j)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < ε)
    (line : ∀ z, 0 ≤ z → deficit θ z ≤ a + b*z) :
    q.due θ j β ≤
      q.countPrice u b * q.paid j β + ε*(q.t+1:ℝ)*(∑ s, q.expense j β s) +
        q.blockPrice w k a ε j := by
  have m := sum_le_sum (s:=univ) fun s _ => g.byName s β lo hi ha hb e line
  have t := sum_le_sum (s:=univ) fun y _ => r.drift_all g.left β y
  rw [sum_comm,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at t
  have f := q.blocked_total j β
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,all_solid] at m
  refine m.trans ?_
  unfold countPrice blockPrice K
  unfold Trial.paid at f ⊢
  linarith only [f,t]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A single allowance for all reported color patterns -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem volume_lb (q : Trial) (j : q.Label) :
    q.M*q.K ≤ ∑ s, q.volume j s := by
  rw [M]
  have t (s : q.Name) : q.C*q.K ≤ q.volume j s := by
    apply mul_le_mul_of_nonneg_right _ q.base_nn.1
    have l := Nat.cast_le (α:=ℝ) |>.mpr (card_bounds (q.candidates j) (q.hash s) q.R).1
    simpa only [C,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
      using l
  have g := sum_le_sum (s:=univ) fun s _ => t s
  simp only [sum_const,nsmul_eq_mul,card_univ,Name,Fintype.card_fin,← mul_assoc] at g
  exact g

theorem volume_sum (q : Trial) : ∑ j, ∑ s, q.volume j s = q.area*q.K := by
  simp only [volume,area,Nat.cast_sum,← sum_mul]

theorem reports_size (q : Trial) (j : q.Label) :
    (Fintype.card (q.Reports j):ℝ) ≤ q.E^q.t := by
  simp only [Reports,Word,E,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (q.sites j)

theorem block_sum (q : Trial) (w k : ℕ) {a ε δ : ℝ} (ha : 0 ≤ a) (u : 0 < ε)
    (m : (2:ℝ)^k ≤ δ*q.M) :
    (∑ j, ∑ _ : q.Reports j, q.blockPrice w k a ε j) ≤
      q.E^q.t*(q.area*q.K*(δ+q.rent w a ε) + (q.K*q.K)*(q.E*a/w)) := by
  have r := q.base_nn
  have c := q.rent_nn w ha u
  have t (j : q.Label) : 0 ≤ q.blockPrice w k a ε j := by
    refine add_nonneg (mul_nonneg r.1 (by positivity)) (sum_nonneg fun s _ => add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) r.1) c)
      (mul_nonneg (q.load_nn _ _) (div_nonneg (mul_nonneg r.2.1 ha) (Nat.cast_nonneg _))))
  have p (j : q.Label) : q.K*2^k ≤ (∑ s, q.volume j s)*δ := by
    have d := nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤ 2^k).trans m) q.M_pos
    exact (mul_le_mul_of_nonneg_left m r.1).trans (by
      rw [show q.K*(δ*q.M) = q.M*q.K*δ by ring]
      exact mul_le_mul_of_nonneg_right (q.volume_lb j) d)
  simp only [sum_const,nsmul_eq_mul,card_univ]
  apply (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (q.reports_size j) (t j)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg r.2.1 _)
  unfold blockPrice
  apply (sum_le_sum fun j _ => add_le_add (p j) le_rfl).trans
  simp only [sum_add_distrib,← sum_mul,volume_sum,load,used_sum]
  unfold K
  exact le_of_eq (by ring)

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The raw upper estimate before the embedding of the colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Upper estimate for total normalized shortfall before encoding the output triples. -/
@[expose] def estimate (q : Trial) (w u : ℕ) (a b ε δ : ℝ) :=
  q.countPrice u b + ε*(q.t+1:ℝ)*2 +
    q.E^q.t*(q.area/q.K*(δ+q.rent w a ε)+q.E*a/w)

theorem K_pos (q : Trial) : 0 < q.K := by unfold K; exact_mod_cast Fintype.card_pos
theorem E_pos (q : Trial) : 0 < q.E := by unfold E; positivity

/-- Unnormalized shortfall summed over all labels and their report color lists. -/
@[expose] def bill (q : Trial) (θ : ℝ) :=
  ∑ j, ∑ β, q.due θ j β

variable {θ a b ε δ : ℝ} {d k u : ℕ}

theorem Valid.estimate (g : q.Valid w h v) (r : q.Reader d k u)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < ε)
    (line : ∀ z, 0 ≤ z → deficit θ z ≤ a + b*z) (m : (2:ℝ)^k ≤ δ*q.M) :
    q.bill θ ≤ q.K*q.K*q.estimate w u a b ε δ := by
  have t := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ)
    fun β _ => g.row_price r j β lo hi ha hb e line
  simp only [sum_add_distrib,← mul_sum,Trial.paid,row_sum] at t
  apply t.trans
  have p : (∑ j, ∑ β, ∑ s, q.expense j β s) ≤ q.K*(q.K*2) := q.expenses
  apply (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left p (by positivity)))
    (q.block_sum w k ha e m)).trans
  change q.countPrice u b*(q.K*q.K) + _ + _ ≤ _
  have l := q.K_pos
  unfold Trial.estimate
  apply le_of_eq
  field_simp

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Multiplying the slot bound by the price per cell -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Bill

variable {E x a b t δ A Z c γ α : ℝ}

theorem square (u : 1 ≤ x) (h : x^2 ≤ E) : x ≤ E :=
  (le_self_pow₀ u (by decide : (2:ℕ)≠0)).trans h

theorem product (u : 1 ≤ x) (h : x^2 ≤ E) (l : 0 ≤ a)
    (g : a ≤ 2*E^2) (v : 0 ≤ α) (j : 0 ≤ c) (m : c ≤ γ)
    (s : a*c ≤ 2+γ) (r : A ≤ (1+α/E)*c+1/E^4) :
    A*(a+4/x) ≤ a*c + (α*(2+γ)+4*(1+α)*γ+6)/x := by
  have b := square u h
  have d := u.trans b
  have p : 0 < x := by linarith
  have e : 0 < E := p.trans_le b
  have z : 0 ≤ γ := j.trans m
  have f : (α/E)*(a*c) ≤ α*(2+γ)/x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left s v) p b
  have i : (1+α/E)*c*(4/x) ≤ 4*(1+α)*γ/x := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ p.le
    have o : (1+α/E)*c ≤ (1+α)*γ :=
      mul_le_mul (add_le_add le_rfl (div_le_self v d)) m j (by positivity)
    linarith only [o]
  have y : a+4/x ≤ 6*E^2 := by
    linarith only [g,div_le_self (by norm_num : (0:ℝ) ≤ 4) u,
      one_le_pow₀ (n:=2) d]
  have k : (1/E^4)*(a+4/x) ≤ 6/x := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ p]
    have w := mul_le_mul_of_nonneg_left (b.trans (le_self_pow₀ d (by decide : (2:ℕ) ≠ 0)))
      (by positivity : 0 ≤ 6*E^2)
    linarith only [mul_le_mul_of_nonneg_right y p.le,w]
  refine (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ a + 4/x)).trans ?_
  simp only [div_eq_mul_inv] at f i k ⊢
  linarith only [f,i,k]

end PolylogExtractors.ChangeCurve.Bill

end

/-! ## Prices of truncated reads, defective slots and finite color samples -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Bill

variable {E x a b t δ A Z c γ α : ℝ}

theorem local_price (u : 1 ≤ x) (h : x^2 ≤ E)
    (d : δ ≤ 1) (r : b ≤ 1/E) (s : Z ≤ 1) :
    δ+(E*(a+b) + (1/(1/x)+1/x*Z)) ≤ E*(a+4/x) := by
  have p : 0 < x := by linarith
  have v : 0 < E := p.trans_le (square u h)
  have i : 1/x*Z ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) s).trans (div_le_self zero_le_one u)
  have z := (mul_le_mul_of_nonneg_left r v.le).trans_eq (mul_one_div_cancel v.ne')
  rw [one_div,one_div,inv_inv]
  have f : x ≤ E*(1/x) := by rw [← mul_div_assoc,le_div_iff₀ p]; nlinarith only [h]
  simp only [div_eq_mul_inv] at i f ⊢
  linarith only [d,i,z,u,f]

theorem report_price (u : 1 ≤ x) (h : x^2 ≤ E)
    (s : E^2 ≤ Z) (v : Z ≤ A) (n : 0 ≤ t) :
    (1+2*E)*(1/Z)+t/A ≤ (3+t)/x := by
  have m := square u h
  have p : 0 < x := by linarith
  have e : 0 < E := p.trans_le m
  have a : E ≤ Z := (le_self_pow₀ (u.trans m) (by decide : (2:ℕ)≠0)).trans s
  rw [add_div,mul_one_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_left n p (m.trans (a.trans v)))
  rw [div_le_div_iff₀ (e.trans_le a) p]
  have j := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 1+2*E)
  have k := le_self_pow₀ (u.trans m) (by decide : (2:ℕ)≠0)
  linarith only [s,j,k]

theorem trunc_price (t : ℕ) (u : 1 ≤ x) (h : x^2 ≤ E) (g : a ≤ 2*E^2) :
    E^t*(E*a/E^(4*(t+1))) ≤ 2/x := by
  have b := square u h
  have d := u.trans b
  have p : 0 < x := by linarith
  have e : 0 < E := p.trans_le b
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) p]
  have c := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ E^(t+1)*x)
  have i := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*E^(t+1)*E^2)
  have s := pow_le_pow_right₀ d (show t+1+2+1 ≤ 4*(t+1) by omega)
  rw [pow_add,pow_add,pow_succ,pow_one] at s
  rw [pow_succ] at c i
  linarith only [c,i,s]

end PolylogExtractors.ChangeCurve.Bill

end
