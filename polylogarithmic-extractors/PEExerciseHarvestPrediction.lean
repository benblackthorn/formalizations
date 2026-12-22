module

public import PEExerciseProducts
public import PEExerciseHarvestCut
import PEConsequences
import PEProofs

public section
noncomputable section

/-! # Both inputs have proper and unequal entropy at the stated circuit threshold -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale Maximum

/-- Depth-two prediction problem with log fan-in bounded by the squared scale. -/
abbrev Trial (K C : ℕ) := Harvest.Scale.Instance 2 2 K C

/-- Beyond `N` the first entropy meets threshold and the second exceeds it by one. -/
@[expose] def Ready {K C : ℕ} (i : Trial K C) (N : ℕ) : Prop :=
  N < i.n ∧ 16 ≤ i.x ∧ i.x = price C K * scale i.n ^ power 2 2 ∧
    i.x + 1 = i.y ∧ i.y + 3 ≤ i.n

theorem trial {K C : ℕ} (c : 1 ≤ C) (N : ℕ) : ∃ i : Trial K C, Ready i N := by
  obtain ⟨b,hb,u⟩ := eventual (2*price C K) (power 2 2)
  let n := b+N
  let k := price C K * scale n ^ power 2 2
  have hn : 2 ≤ n := hb.trans (Nat.le_add_right _ _)
  have hk : 2*k ≤ n := by
    rw [show 2*k = 2*price C K * scale n ^ power 2 2 from (Nat.mul_assoc _ _ _).symm]
    exact u _ (Nat.le_add_right _ _)
  have hp : 1 ≤ price C K := by
    change 0 < price C K
    unfold price
    positivity
  have d : 16 ≤ k :=
    (show 16 ≤ scale n by unfold scale;omega).trans
      ((Nat.le_self_pow (show power 2 2 ≠ 0 by decide) _).trans
        (Nat.le_mul_of_pos_left _ hp))
  let i : Trial K C := ⟨n,k,k+1,hn,by omega,by omega,
    le_min (le_refl _) (Nat.le_succ k)⟩
  exact ⟨i,show N < n by unfold n; omega,d,rfl,rfl,show k+1+3 ≤ n by omega⟩

end PolylogExtractors.Exercise.Applications

end

/-! ## A concrete prediction comparison and its low-rank submatrix obstruction -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale Maximum

variable {D P K C m : ℕ}

/-- Absolute prediction advantage for the initial output bit on independent padded sources. -/
@[expose] def bias (i : Instance D P K C) (b : Mode) (F : Word i.n × Word i.n → Word m)
    (G : Word i.n → Word i.n → Prop) : ℝ :=
  |(∑ x, ∑ y, padded i.n i.x x * padded i.n i.y y *
      (if G x y ↔ high (F (read b x y)) then 1 else 0)) - 1/2|

/-- Padded inputs witness extraction, small rectangle advantage and high probabilistic rank of
the first bit. -/
@[expose] def Applied (i : Instance D P K C) (b : Mode)
    (F : Word i.n × Word i.n → Word m) : Prop :=
  let X : Word i.x → Word i.n := window i.n 0
  let Y : Word i.y → Word i.n := window i.n 0
  1 ≤ m ∧ BalancedPredicate (high (n := m)) ∧
  Source (padded i.n i.x) i.x ∧ Source (padded i.n i.y) i.y ∧
  Low (fun x y : Word i.n => sign (rectangle x y)) i.goal.ρ ∧
  Shortfall.adv b (padded i.n i.x) (padded i.n i.y) (fun x _ => window 1 0 x)
    (fun x y => F (read b x y)) ≤ 1/(2:ℝ)^bits i.n ∧
  bias i b F rectangle ≤ 1/(2:ℝ)^bits i.n ∧
  ¬ Low (fun x y => sign (high (F (read b (X x) (Y y))))) i.goal.ρ

theorem apply_prediction (i : Instance D P K C) (b : Mode)
    (F : Word i.n × Word i.n → Word m) (w : withError i.goal b F)
    (h : Predicates i.goal b F) : Applied i b F := by
  have a := padded_source i.hx
  have d := padded_source i.hy
  have t := balanced (n := m) h.1
  have u := rectangle_low i.n i.goal.ρ
  obtain ⟨p,q⟩ := h.2 high t
  have j : 1 ≤ bits i.n := le_trans (by decide) (bits_bounds i.hn).1
  have r := w (1/(2:ℝ)^bits i.n) (by positivity) (dyadic j)
    _ _ (fun x _ => window 1 0 x) a d (Shortfall.seen (window 1 0) i.goal.ρ)
  refine ⟨h.1,t,a,d,u,?_,
    p _ _ a d rectangle u (1/(2:ℝ)^bits i.n) (by positivity) (dyadic j),?_⟩
  · cases b
    · exact r
    exact r.1
  exact q ⟨_,Compression.pad i.hx⟩ ⟨_,Compression.pad i.hy⟩

end PolylogExtractors.Exercise.Applications

end

/-! ## A depth-two test for avoiding the support under one of two shifts -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale Maximum

variable {K C n : ℕ}

/-- The supports are disjoint directly or after shifting the second word one index down. -/
@[expose] def avoids (x y : Word n) : Prop :=
  ∃ i : Fin 2, ¬∃ j : Fin n, x j = 1 ∧ digit y (i.val+j.val) = 1

theorem two_layers (n : ℕ) : ObservationTree (2^(scale n ^ 2)) 2 (avoids (n := n)) := by
  have h : 1 ≤ scale n ^ 2 := (ones n).1.trans (ones n).2.1
  have q : n ≤ 2^(scale n ^ 2) := by
    refine (show n ≤ 2*n by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_)
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_left _ _).trans (ones n).2.1)
  have v : 2 ≤ 2^(scale n ^ 2) := (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  exact .join (fun i : Fin 2 => fun x y =>
    ¬∃ j : Fin n, x j = 1 ∧ digit y (i.val+j.val) = 1) v (fun i =>
      .neg (.join (fun j : Fin n => fun x y => x j = 1 ∧ digit y (i.val+j.val) = 1)
        q (fun j => .rect (fun x => x j = 1) (fun y => digit y (i.val+j.val) = 1))))

theorem both_values {i : Trial K C} {N : ℕ} (h : Ready i N) :
    avoids (window i.n 0 (0 : Word i.x)) (window i.n 0 (0 : Word i.y)) ∧
      ¬avoids (window i.n 0 (1 : Word i.x)) (window i.n 0 (1 : Word i.y)) := by
  have a := h.2.1
  have b := h.2.2.2.1
  have c := i.hn
  constructor
  · exact ⟨0,by simp [window,digit]⟩
  · rintro ⟨j,v⟩
    apply v
    refine ⟨⟨0,by omega⟩,?_⟩
    simp [window,digit,show 0 < i.x by omega,show j.val < i.n by omega,show j.val < i.y by omega]

end PolylogExtractors.Exercise.Applications

end

/-! ## One explicit map controls both a rectangle and a depth-two formula -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale Maximum

theorem hierarchy_applied :
    ∃ K C : ℕ, 1 ≤ K ∧ 1 ≤ C ∧ (∀ b : Mode,
      (∀ N : ℕ, ∃ i : Trial K C, Ready i N ∧
        avoids (window i.n 0 (0 : Word i.x)) (window i.n 0 (0 : Word i.y)) ∧
        ¬avoids (window i.n 0 (1 : Word i.x)) (window i.n 0 (1 : Word i.y))) ∧
      Construct (fun i : Trial K C => i.n) (fun i => i.goal.length b i.goal.r)
        (fun i => i.goal.data) (fun i F => Applied i b F ∧
          bias i b F avoids ≤ 1/(2:ℝ)^bits i.n ∧
          ∀ d : ℕ, 2^d ≤ i.n → bias i b F avoids ≤ 1/(i.n:ℝ)^d)) := by
  obtain ⟨K,C,_,a,c,_,run⟩ := Results.hierarchy 2 2 (by decide) (by decide)
  refine ⟨K,C,a,c,?_⟩
  intro b
  obtain ⟨F,g,p⟩ := run b
  refine ⟨?_,F,?_,p⟩
  · intro N
    obtain ⟨i,m⟩ := trial (K := K) c N
    exact ⟨i,m,both_values m⟩
  intro i
  obtain ⟨w,u,t⟩ := g i
  have l : 1 ≤ scale i.n ^ 2 := (ones i.n).1.trans (ones i.n).2.1
  have e : bias i b (F i) avoids ≤ 1/(2:ℝ)^bits i.n :=
    t high (balanced u.1) _ _ (padded_source i.hx) (padded_source i.hy)
      _ l le_rfl avoids (two_layers i.n)
  exact ⟨apply_prediction i b _ w u,e,fun d hd => e.trans (Harvest.Scale.negligible d hd)⟩

theorem negligible_applied :
    1/(2:ℝ)^bits (2^16) ≤ 1/(((2^16:ℕ):ℝ)^16) ∧
    1/(2:ℝ)^bits (2^97) ≤ 1/(((2^97:ℕ):ℝ)^97) :=
  ⟨Harvest.Scale.negligible 16 le_rfl,Verified.negligible 97 le_rfl⟩

/-- Test bit `k` of pair `j` in four-bit block `i`. -/
abbrev blockBit {n : ℕ} (i j k : Fin 2) (x : Word n) : Prop :=
  digit x (4*i.val + 2*j.val + k.val) = 1

/-- In one four-bit block, both adjacent pairs contain a common one. -/
@[expose] def pairedHits {n : ℕ} (x y : Word n) : Prop :=
  ∃ i, ¬∃ j, ¬∃ k, blockBit i j k x ∧ blockBit i j k y

theorem three_layers (n : ℕ) : ObservationTree (2^1) 3 (pairedHits (n := n)) := by
  refine .join (fun i : Fin 2 => fun x y =>
    ¬∃ j, ¬∃ k, blockBit i j k x ∧ blockBit i j k y) le_rfl ?_
  intro i
  refine .neg (.join (fun j : Fin 2 => fun x y =>
    ¬∃ k, blockBit i j k x ∧ blockBit i j k y) le_rfl ?_)
  intro j
  exact .neg (.join (fun k : Fin 2 => fun x y => blockBit i j k x ∧ blockBit i j k y)
    le_rfl (fun k => .rect (blockBit i j k) (blockBit i j k)))

/-- At full entropy, test the first output bit by a depth-three circuit on eight pairs of bits. -/
theorem depth_three :
    ∃ K C : ℕ, 1 ≤ K ∧ 1 ≤ C ∧ ∃ i : Instance 3 1 K C, 8 ≤ i.n ∧ i.x = i.n ∧ i.y = i.n ∧
      ∃ F : (Word i.n × Word i.n → Word (i.goal.length .pair i.goal.r)),
        withError i.goal .pair F ∧ Predicates i.goal .pair F ∧ CircuitBound 3 1 i.goal .pair F ∧
        Applied i .pair F ∧ bias i .pair F pairedHits ≤ 1/(2:ℝ)^bits i.n := by
  obtain ⟨K,C,N,a,c,room,run⟩ := Verified.hierarchy 3 1 (by decide) (by decide)
  let n := N + 8
  have hn : 8 ≤ n := Nat.le_add_left _ _
  have e := room n (Nat.le_add_right N 8)
  let i : Instance 3 1 K C := ⟨n,n,n,by omega,le_rfl,le_rfl,le_min e e⟩
  obtain ⟨F,g,_⟩ := run .pair
  obtain ⟨w,u,t⟩ := g i
  refine ⟨K,C,a,c,i,hn,rfl,rfl,F i,w,u,t,apply_prediction i .pair _ w u,?_⟩
  exact t high (balanced u.1) _ _ (padded_source i.hx) (padded_source i.hy)
    1 le_rfl (by rw [pow_one]; exact (ones i.n).1) pairedHits (three_layers i.n)

end PolylogExtractors.Exercise.Applications

end

/-! ## A uniform prediction application at both exact output lengths -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset Harvest Harvest.Scale Maximum

/-- At one dimension and equal entropy thresholds, test ordinary sum extraction
and the scores for the parity source and the chain of queries. -/
@[expose] def AtCut (A n : ℕ) :=
  ∃ D k : ℕ, 1 ≤ D ∧ 2*bits n+3 ≤ k ∧ k+k ≤ n ∧
    (∃ F : Word n × Word n → Word (k-(2*bits n+2)),
      Shortfall.adv .sum (padded n k) (padded n k) (fun _ _ => (0 : Word 0))
        (fun x y => F (x+y,0)) ≤ 1/(2:ℝ)^(bits n+2)) ∧
    ∃ g : Code A D, Uniform g ∧ AppliedCut g n k k (bits n)

theorem trial_with_cut {A C : ℕ} (c : 1 ≤ C) (o : Ordinary A) (v : Views A) (M : ℕ) :
    ∃ i : Trial 1 C, Ready i M ∧ AtCut A i.n := by
  obtain ⟨B,b,ordinary⟩ := o
  obtain ⟨F,h,_⟩ := ordinary .sum
  obtain ⟨D,d,g,p,u⟩ := deploy v
  obtain ⟨L,_,pay⟩ := eventual (4*(3*B+D)+20) 6
  obtain ⟨i,t⟩ := trial (K := 1) c (M+L)
  have above := t.1
  let k := Harvest.Scale.cost (3*B+D) i.n
  have room : 2*k+2*delay i.n 1 (bits i.n) ≤ i.n :=
    overhead (C := 3*B+D) (pay i.n (by omega))
  have both : k+k ≤ i.n := by omega
  have left : Harvest.Scale.cost (3*B) i.n ≤ k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right (3*B) D))
  have right : Harvest.Scale.cost D i.n ≤ k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_left D (3*B)))
  let j : ViewCases A (3*B) :=
    ⟨view i.n k k (bits i.n),logarithmic A (by omega) i.hn left left both⟩
  have r : 0+(2*(bits i.n+2)-2)+24 ≤ min k k := (h (liftView j)).1
  have s := (h (liftView j)).2 (1/(2:ℝ)^(bits i.n+2)) (by positivity)
    (dyadic (b := bits i.n+2) (by omega))
  have z : Source (padded i.n k) k := padded_source (by omega)
  refine ⟨i,⟨by omega,t.2⟩,D,k,d,by omega,both,?_,g,p,
    u _ _ _ _ (logarithmic A d i.hn right right both) (by unfold loaded;omega)⟩
  have eq : (liftView j).val.length .sum (liftView j).val.r = k-(2*bits i.n+2) :=
    view_length j
  rw [← eq]
  exact ⟨F (liftView j),(s _ _ (fun _ _ => 0) z z (silent (0 : Word 0))).1⟩

theorem prediction_applied :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ (∀ b : Mode,
      (∀ N : ℕ, ∃ i : Trial 1 C, Ready i N ∧ AtCut A i.n) ∧
      Construct (fun i : Trial 1 C => i.n) (fun i => i.goal.length b i.goal.r)
        (fun i => i.goal.data) (fun i F =>
          i.goal.standard A C b ∧ withError i.goal b F ∧ Applied i b F)) := by
  obtain ⟨A,hA,o,⟨C,hC,test⟩,v⟩ := Harvest.result
  refine ⟨A,C,hA,hC,?_⟩
  intro b
  let t : Trial 1 C → Harvest.PredictionCases A C b := fun i =>
    ⟨i.goal,eligible A b hC i.hn i.hx i.hy i.fit⟩
  obtain ⟨F,g,p⟩ := test b
  refine ⟨trial_with_cut hC o v,fun i => F (t i),?_,?_⟩
  · intro i
    obtain ⟨w,u⟩ := g (t i)
    exact ⟨(t i).property.1,w,apply_prediction i b _ w u⟩
  exact p.lift (fun z : Calls (fun i : Trial 1 C => i.n) => ⟨t z.1,z.2⟩)
    0 (.self _) (fun _ _ => rfl)

/-- In sum mode the same map handles the rectangle and the submatrix test
on one pair of unequal proper entropies above dimension 4096. -/
theorem sum_prediction :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ i : Trial 1 C, Ready i 4096 ∧
      AtCut A i.n ∧ i.goal.standard A C .sum ∧
      ∃ F : (Word i.n × Word i.n → Word (i.goal.length .sum i.goal.r)),
        withError i.goal .sum F ∧ Applied i .sum F := by
  obtain ⟨A,a,o,⟨C,c,t⟩,v⟩ := Verified.prediction
  obtain ⟨i,r,z⟩ := trial_with_cut c o v 4096
  let j : Harvest.PredictionCases A C .sum :=
    ⟨i.goal,eligible A .sum c i.hn i.hx i.hy i.fit⟩
  obtain ⟨F,g,_⟩ := t .sum
  obtain ⟨w,u⟩ := g j
  exact ⟨A,C,a,c,i,r,z,j.property.1,F j,w,apply_prediction i .sum _ w u⟩

end PolylogExtractors.Exercise.Applications

end
