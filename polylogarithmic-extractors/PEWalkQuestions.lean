module

public import PENumeralLast
public import PESampleUnified
import PEJointCellsFour
import PEConsequences
import PEProofs

public section
noncomputable section

/-! # Two observation classes at unit load and cutoff 16 -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Bin Real

/-- For two nonnegative cells averaging one, the unique pair satisfying `Touch f 1 (1/2)` attains
the maximum `v`. -/
@[expose] def Sites (f : ℝ → ℝ) (v : ℝ) :=
  (∃ (z : Fin 2 → ℝ) (x y : ℝ), Feasible 1 z ∧ (∑ i, f (z i))/2 = v ∧
    Set.range z = {x,y} ∧
    let q := (Nat.card {i // z i = x} : ℝ)/2
    Touch f 1 q x y ∧ ∀ a b : ℝ, Touch f 1 q a b → a = x ∧ b = y) ∧
  let val := fun z : Fin 2 → ℝ => (∑ i, if 16 < z i then √(z i)/2 else f (z i))/2
  (∃ z, Feasible 1 z ∧ val z = v) ∧ ∀ z, Feasible 1 z → val z ≤ v

private theorem sites {f : ℝ → ℝ} {v : ℝ} {z : Fin 2 → ℝ}
    (h : Feasible 1 z) (e : (∑ i, f (z i)) / ((2:ℕ)* (1:ℝ)) = v)
    (g : Form f 2 1 v) (d : Trim f 2 1 v) : Sites f v := by
  obtain ⟨x,y,a,c⟩ := g le_rfl z h e
  refine ⟨⟨z,x,y,h,by simpa using e,a,?_⟩,?_⟩
  · simpa using c
  simpa using d 16 (by norm_num)

theorem levels_applied :
    Sites loss (psi 2 1) ∧ Sites (binLoss 128) (phi 128 2 1) ∧
    2/5 < psi 2 1 ∧ 399/1000 < phi 128 2 1 ∧ 2/5 < phi 4096 2 1 := by
  obtain ⟨⟨x,hx⟩,f,r,_,w⟩ := Verified.levels 2 1 (by decide) le_rfl
  obtain ⟨⟨y,hy,e⟩,g,q,k,_⟩ := w 128 (by norm_num)
  have j := (w 4096 (by norm_num)).2.2.2.1
  have b := Proofs.split.2.1
  norm_num only [Nat.cast_one] at hx f r hy e g q k j
  exact ⟨sites hx.1 hx.2 f r,sites hy e g (q (by norm_num)),
    by linarith only [b],by linarith only [k,b],by linarith only [j,b]⟩

end PolylogExtractors.Numeral

end

/-! ## Unequal thresholds with either input observed for pairs and the first for sums -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Shortfall

/-- Two 26-bit inputs with entropies 20 and 21 and one observed bit. -/
@[expose] def sampleContext : Context := ⟨26,20,21,1,1⟩
/-- Concatenate the first twenty bits of each input in order. -/
@[expose] def pairHead (x y : Word 26) : Word 40 :=
  Fin.append (window 20 0 x) (window 20 0 y)
/-- Retain the first nineteen bits of the binary sum. -/
@[expose] def sumHead (x y : Word 26) : Word 19 := window 19 0 (x+y)

/-- Some admissible sources and one bit from the selected input force error above 39%. -/
@[expose] def Forced {l : ℕ} (m : Mode) (right : Bool) (F : Word 26 → Word 26 → Word l) :=
  ∃ μ ν, ∃ f : Word 26 → Word 1, Source μ 20 ∧ Source ν 21 ∧
    let A := fun x y => if right then f y else f x
    Observed A 1 ∧ 39/100 < adv m μ ν A F

theorem lower_applied :
    Forced .pair false pairHead ∧ Forced .pair true pairHead ∧ Forced .sum false sumHead := by
  have a : sampleContext.k₁ ≤ sampleContext.n := by decide
  have b : sampleContext.k₂ ≤ sampleContext.n := by decide
  have c : sampleContext.u+0 ≤ sampleContext.small := by decide
  obtain ⟨q,r,f,i,j,k,d⟩ := Verified.lower (mode := .pair) a b c pairHead
  obtain ⟨s,t,g,l,h,o,e⟩ := Verified.reverse a b c pairHead
  obtain ⟨u,v,w,x,y,z,p⟩ := Shortfall.profile (mode := .sum) a b c sumHead
  obtain ⟨m,n⟩ := levels_applied.2.2.2
  refine ⟨⟨q,r,f,i,j,k,lt_of_lt_of_le ?_ d⟩,⟨s,t,g,l,h,o,lt_of_lt_of_le ?_ e⟩,
    ⟨u,v,w,x,y,z,lt_of_lt_of_le ?_ p⟩⟩ <;>
    norm_num [sampleContext,Context.lack,Disclosure.ambient,Context.available] <;> linarith

end PolylogExtractors.Numeral

end

/-! ## Admissible parameters for the two eighth-order frames -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open JointCells Sample

/-- Half-entropy inputs with one observed bit, two further bits of loss and eight factorial
moments. -/
@[expose] def eighth (j : ℕ) : CellCase := ⟨⟨N j,K j,K j,1,1⟩,2,8⟩

theorem eighth_input (A C : ℕ) :
    ∃ j : ℕ, ∃ i : Domain A C, i.val = eighth j := by
  obtain ⟨j,_,v⟩ := large (budget A (bill C 8)) 1
  have k := cell_screen v .pair (by decide) (by decide)
  exact ⟨j,⟨cell j 8,k.len,k.one,k.two,k.four,k.dvd,cell_paid v⟩,rfl⟩

end PolylogExtractors.Numeral

end

/-! ## Testing the frame comparison at the highest prescribed order -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open JointCells
section

variable {p : CellCase} {m : Mode}

/-- A fresh frame witnesses the signed highest factorial moment bound and normalized deficit
estimate. -/
@[expose] def SignedAt (p : CellCase) (m : Mode) (A : Obs p) :=
  ∃ q : Frame p m, q.Ready ∧ 2*p.precision ≤ q.key.d ∧ q.Fresh ∧
    Observed A p.ρ ∧ Law p m A (q.hits A) q.keep ∧
    |avg (fun z : p.Trial m => if q.keep z then
      sign (z.1.2 = 0) * (((q.hits A z).descFactorial p.H : ℝ) -
        CellTable.target p m A z ^ p.H) else 0)| ≤ ε p ∧
    deficit A (q.hits A) ≤ 1/(2*Real.sqrt (load p))

private theorem signed {q : Frame p m} {A : Obs p} (h : q.Ready)
    (v : 2*p.precision ≤ q.key.d) (f : q.Fresh) (o : Observed A p.ρ)
    (l : Law p m A (q.hits A) q.keep) (k : 4 ≤ p.H) : SignedAt p m A := by
  refine ⟨q,h,v,f,o,l,l.moment p.H le_rfl (fun r => sign (r.2 = 0)) ?_,l.four k⟩
  intro r
  by_cases e : r.2 = 0 <;> simp [sign,e]

end

theorem moments_applied :
    ∃ j : ℕ, let p := eighth j
    let A : Obs p := Sample.bit 1
    A 0 0 ≠ A 1 0 ∧ A 0 0 ≠ A 0 1 ∧ SignedAt p .pair A ∧ SignedAt p .sum A := by
  obtain ⟨r,i,h⟩ := Headline.seed
  obtain ⟨a⟩ := kit_of h staggered_reads
  obtain ⟨B,_,g⟩ := domain a i
  obtain ⟨j,y,ey⟩ := eighth_input r B
  let p := eighth j
  have e : Admit a p := by unfold p;rw [← ey];exact g y
  have k : 4 ≤ p.H := by change 4 ≤ 8;decide
  obtain ⟨X⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Word (Sample.K j)) ≤ Fintype.card (Word (Sample.N j)) by
      rw [TV.card,TV.card]; exact Nat.pow_le_pow_right (by decide) (Sample.small_le _))
  obtain ⟨l,t⟩ := Sample.varies (by unfold Sample.K;omega : 0 < Sample.K j) (by decide : 0 < 1)
  have o : Observed (Sample.bit (n := Sample.K j) 1) 1 := Sample.observed _ _ _
  have r₁ := e.pair.ready X X
  have r₂ := e.sum.ready X X
  have f₁ := e.pair.pair_fresh X X
  have f₂ := e.sum.sum_fresh X X
  have a₁ := Verified.moments r₁ e.pair.pay.precision f₁ o
  have a₂ := Frame.Ready.law r₂ e.sum.pay.precision f₂ o
  exact ⟨j,l,t,signed r₁ e.pair.pay.precision f₁ o a₁ k,
    signed r₂ e.sum.pay.precision f₂ o a₂ k⟩

end PolylogExtractors.Numeral

end

/-! ## The seventh moment and exact discrepancy for `H = 4` -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Harvest.Parity

theorem parity_applied :
    (∀ i, 0 ≤ oddLaw 4 i) ∧ (∑ i ∈ range 9, oddLaw 4 i) = 1 ∧
    (∑ i ∈ range 9, oddLaw 4 i * i) = 4 ∧
    (∑ i ∈ range 9, oddLaw 4 i * (i:ℝ)^7) =
      ∑ i ∈ range 9, Sampling.bin 8 (1/2) i * (i:ℝ)^7 ∧
    conditionedLoss 4 / 4 - binLoss 8 4 / 4 = 5/256 := by
  obtain ⟨a,b,c,d,e,_⟩ := Verified.parity (H := 4) (by decide) (by decide)
  have v := d 7 (by decide)
  have k : (4-1 : ℕ).centralBinom = 20 := by decide
  norm_num [k] at c e
  exact ⟨a,b,c,v,e⟩

end PolylogExtractors.Numeral

end

/-! ## Holding the list size and ambient dimension fixed across the rounding tests -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Sample

/-- Five-change instance gaining three entropy bits over the blocked case, meeting the extra-bit
criterion. -/
@[expose] def plusThree (j : ℕ) := listCase j (6*j+6) 1 5

private theorem larger (j : ℕ) :
    (plusThree j).m = j ∧ (plusThree j).second := by
  have m : (plusThree j).m = j := by
    simp only [ListCase.m,ListCase.effective,plusThree,listCase]
    omega
  have u : (plusThree j).slack = 0 := by
    rw [ListCase.slack,m]
    simp only [ListCase.effective,plusThree,listCase]
    omega
  refine ⟨m,?_⟩
  rw [ListCase.second,ListCase.ratio,u]
  norm_num [ListCase.increment,ListCase.preferred,ListCase.eps,plusThree,listCase]

/-- At five changes and error one half, three additional entropy bits
leave the base length unchanged and change the exact optimum. -/
theorem rounding_applied :
    ∃ A C D c : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ c ∧
    ∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧ 2 ≤ j ∧
      let v := blocked j
      let w := plusThree j
      w.k = v.k+3 ∧ v.m = j ∧ w.m = j ∧ v.blocked ∧ ¬ v.first ∧ w.second ∧
      (∀ m : Mode, Lists A C D c v m ∧ Lists A C D c w m ∧
        Sample.ExactLength v m j ∧ Sample.ExactLength w m (j+1)) := by
  obtain ⟨A,h,u,v⟩ := Verified.rounding
  obtain ⟨C,D,c,x,y,z,t⟩ := install u v
  refine ⟨A,C,D,c,h,x,y,z,?_⟩
  intro M
  obtain ⟨j,n,b⟩ := large (surcharge (C+D)) (M+2)
  obtain ⟨i,a,g⟩ := blocked_case j
  obtain ⟨k,f⟩ := larger j
  refine ⟨j,by omega,by omega,rfl,i,k,a,g,f,?_⟩
  intro m
  have l : Lists A C D c (blocked j) m := hit t b (by unfold K;omega)
    (by unfold N K;omega) le_rfl (by decide) (by decide) (by decide) m
  have r : Lists A C D c (plusThree j) m := hit t b (by unfold K;omega)
    (by unfold N K;omega) le_rfl (by decide) (by decide) (by decide) m
  exact ⟨l,r,(congrArg (Sample.ExactLength (blocked j) m) i).mp (l.base (.inr (.inl a))),
    (congrArg (Sample.ExactLength (plusThree j) m) (congrArg Nat.succ k)).mp (r.extra f)⟩

/-- With one change and error one half, arbitrarily large examples attain exactly
    the base length in both modes. -/
theorem one_change : ∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧
    (let v := listCase j (K j) 1 1
    ∀ m : Mode, ExactLength v m v.m) := by
  intro M
  obtain ⟨A,_,u,v⟩ := Results.rounding
  obtain ⟨C,D,c,_,_,_,w⟩ := install u v
  obtain ⟨j,n,i⟩ := large (surcharge (C+D)) (M+1)
  refine ⟨j,by omega,?_⟩
  intro _ m
  have b : Lists A C D c (listCase j (K j) 1 1) m :=
    hit w i le_rfl (by unfold N;omega) le_rfl (by decide) le_rfl (by decide) m
  exact b.base (.inr (.inr (.inl rfl)))

end PolylogExtractors.Numeral

end

/-! ## The signed and unsigned estimates on the favored half -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open JointChanges.Plan

/-- Weight even-numbered seeds by two and odd-numbered seeds by zero. -/
@[expose] def halves (q : Expanded.Experiment) (s : q.Ω) := 1 + mark s.val

theorem signed_applied :
    ∃ q : Expanded.Experiment, Genuine q ∧ avg (halves q) = 1 ∧
      (∀ s, halves q s = 0 ∨ halves q s = 2) ∧
      |avg (fun z : q.Trial => halves q z.2.1 * Real.sqrt (q.mean z.1) * q.U z)| ≤ q.p.δ^10 ∧
      avg (fun z : q.Trial => halves q z.2.1 * q.U z ^ 2) ≤
        avg (fun z : q.Trial => halves q z.2.1 * ((Nat.card q.Ω : ℝ)*q.prob z.2.1.val)) +
          8*q.p.δ := by
  obtain ⟨q,h⟩ := genuine
  have a (s : q.Ω) : halves q s = 0 ∨ halves q s = 2 := by
    unfold halves mark
    split <;> norm_num
  have b : avg (halves q) = 1 := by
    unfold halves
    rw [Avg.add,Avg.const,h.1.balanced h.2.1,add_zero]
  refine ⟨q,h,b,a,Verified.second q h.1 (fun _ => halves q) ?_⟩
  intro _ s
  rcases a s with e | e <;> norm_num [e]

end PolylogExtractors.Numeral

end

/-! ## A finite-population check of the one-bit error curve -/

section

open Classical Finset
namespace PolylogExtractors.Walk

open JointCells

/-- Two distinct source entropies, one bit observed and no additional loss. -/
@[expose] def uneven : CellCase := ⟨⟨24,8,12,1,2⟩,0,64⟩

theorem population_applied :
    40633/100000 < Profile uneven .pair ∧ Profile uneven .pair < 40635/100000 ∧
    40633/100000 < Profile uneven .sum ∧ Profile uneven .sum < 40635/100000 := by
  obtain ⟨_, low, high, _⟩ := Verified.twoClasses
  have a := population_gap uneven .pair
  have b := Verified.population uneven .sum
  have a₀ : uneven.toContext.lack .pair = 29 := by decide
  have b₀ : uneven.toContext.lack .sum = 17 := by decide
  have u : 2^uneven.u = 2 := by decide
  have r : load uneven = 1 := pow_zero _
  rw [u, r, a₀, Real.sqrt_one] at a
  rw [u, r, b₀, Real.sqrt_one] at b
  constructor
  · linarith only [low, a.2]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [high, a.1]
  · linarith only [low, b.2]
  · linarith only [high, b.1]

end PolylogExtractors.Walk

end

/-! ## A two-bit transcript with a branch on the first message -/

section

open Classical Finset
namespace PolylogExtractors.Walk

/-- One coordinate from the first word chooses a coordinate of the second. -/
@[expose] def side (a : ZMod 2) : Fin 2 := if a = 0 then 0 else 1

/-- Record the first bit of `x` and the bit of `y` it selects. -/
@[expose] def path (x y : Word 2) : Word 2 :=
  fun i => if i = 0 then x 0 else y (side (x 0))

/-- Test transcript position `j` using the proposed first answer to choose the second query. -/
@[expose] def ask (a : Word 2) (j : Fin 2) (x y : Word 2) :=
  if j = 0 then x 0 = a 0 else y (side (a 0)) = a j

theorem path_spec (a x y : Word 2) : path x y = a ↔ ∀ j, ask a j x y := by
  constructor
  · rintro rfl j
    by_cases h : j = 0 <;> simp [ask, path, h]
  · intro e
    have h : x 0 = a 0 := by simpa [ask] using e 0
    funext j
    by_cases z : j = 0
    · simpa [path, z] using h
    · simpa [path, ask, h, z] using e j

theorem rectangles : Question.Fibres path := by
  intro a
  refine ⟨{x | x 0 = a 0}, {y | ∀ j, j ≠ 0 → y (side (a 0)) = a j}, ?_⟩
  intro x y
  rw [path_spec]
  constructor
  · intro h
    exact ⟨by simpa [ask] using h 0, fun j z => by simpa [ask,z] using h j⟩
  · rintro ⟨h,g⟩ j
    exact if z : j = 0 then by simpa [ask,z] using (show x 0 = a 0 from h)
      else by simpa [ask,z] using g j z

/-- Add the parity of the remaining bits to the first two coordinates.
Each new input bit can change the branch or the answer. -/
@[expose] def probe {n : ℕ} (x : Word n) : Word 2 :=
  fun j => window 2 0 x j + ∑ i : Fin n, if 2 ≤ i.val then x i else 0

private theorem probe_onto {n : ℕ} (hn : 2 ≤ n) : Function.Surjective (probe (n := n)) := by
  intro a
  let x : Word n := fun i => digit a (i.val - 0)
  have hw : window 2 0 x = a := Window.slice (n := n) (m := 0) (by omega) a
  have ht : (∑ i : Fin n, if 2 ≤ i.val then x i else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases h : 2 ≤ i.val
    · rw [ite_eq_left h]
      change digit a (i.val - 0) = 0
      rw [digit, dite_eq_right (show ¬ i.val - 0 < 2 by omega)]
    · exact ite_eq_right h
  refine ⟨x, ?_⟩
  funext j
  rw [probe, hw, ht, add_zero]

/-- A transcript on words of length n with two one-bit messages. -/
@[expose] def transcript (n : ℕ) (x y : Word n) := path (probe x) (probe y)

/-- The second query depends on the first answer. -/
@[expose] def query (n : ℕ) (a : Word 2) (j : Fin 2) (x y : Word n) :=
  ask a j (probe x) (probe y)

theorem transcript_spec (n : ℕ) (a : Word 2) (x y : Word n) :
    transcript n x y = a ↔ ∀ j, query n a j x y :=
  path_spec a (probe x) (probe y)

theorem boxes (n : ℕ) : Question.Fibres (transcript n) := by
  intro a
  obtain ⟨S,T,h⟩ := rectangles a
  exact ⟨{x | probe x ∈ S}, {y | probe y ∈ T}, fun x y => h (probe x) (probe y)⟩

theorem tree (n : ℕ) (a : Word 2) (j : Fin 2) : ObservationTree 4 2 (query n a j) := by
  by_cases z : j = 0
  · have h : query n a j = fun x _ => probe x 0 = a 0 := by
      funext x y
      simp [query,ask,z]
    rw [h]
    exact .eq (fun x => probe x 0) (fun _ => a 0)
  · have h : query n a j = fun _ y => a j = probe y (side (a 0)) := by
      funext x y
      simp [query,ask,z,eq_comm]
    rw [h]
    exact .eq (fun _ => a j) (fun y => probe y (side (a 0)))

end PolylogExtractors.Walk

end

/-! ## Rank bounds strictly below the matrix width in arbitrarily large dimensions -/

section

open Classical Finset
namespace PolylogExtractors.Walk

/-- Postprocessing repeats the parity of the transcript. -/
@[expose] def parity (i : Word 2) : Word 2 := fun _ => i 0 + i 1

/-- All four transcript values occur. -/
theorem all_levels (a : Word 2) : ∃ x y, path x y = a := by
  refine ⟨fun _ => a 0, fun _ => a 1, ?_⟩
  funext j
  fin_cases j <;> simp [path]

theorem small (F : Word 2 → Word 2 → ℝ) : Low F 2 := by
  let M := Matrix.of (fun x y => (F x y : ℂ))
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => M, fun _ => zero_le_one,
    by simp, fun _ => M.rank_le_card_width.trans ?_, ?_⟩
  · simp [Word, ZMod.card]
  · intro x y
    simp [M]

private theorem levels (n : ℕ) (B : Word 2 → Word 2) :
    Allowed (fun x y => B (transcript n x y)) 2 :=
  fun i => (small (fun x y => sign (B (path x y) = i))).pre (probe (n := n)) (probe (n := n))

private theorem questions (n : ℕ) (a : Word 2) (j : Fin 2) :
    Low (fun x y => sign (query n a j x y)) 2 :=
  (small (fun x y => sign (ask a j x y))).pre (probe (n := n)) (probe (n := n))

/-- The budget is strictly smaller than the number of columns and all four transcripts occur. -/
@[expose] def Active (M n r : ℕ) : Prop :=
  M ≤ n ∧ 2^r < Fintype.card (Word n) ∧ ∀ a, ∃ x y, transcript n x y = a

private theorem active {M n r : ℕ} (hm : M ≤ n) (hn : 2 ≤ n) (hr : r < n) : Active M n r := by
  refine ⟨hm, ?_, ?_⟩
  · rw [TV.card]
    exact Nat.pow_lt_pow_right (by decide) hr
  intro a
  obtain ⟨s,t,e⟩ := all_levels a
  obtain ⟨x,hx⟩ := probe_onto hn s
  obtain ⟨y,hy⟩ := probe_onto hn t
  exact ⟨x,y,by rw [transcript,hx,hy,e]⟩

private theorem room (r i : ℕ) : Active (r+2) (r+2+i) r :=
  active (Nat.le_add_right _ _) (by omega) (by omega)

theorem observed_applied : ∀ i : ℕ,
    let M := ((32*(2+1)+1)*6)+2
    Active M (M+i) ((32*(2+1)+1)*6) ∧
    Observed (transcript (M+i)) (32*(2+1)) := by
  intro i
  let n := ((32*(2+1)+1)*6)+2+i
  exact ⟨room _ i,Question.single (A := transcript n) (v := 2) (levels n id)⟩

theorem adaptive_applied : ∀ i : ℕ,
    let M := ((332*(2+1)+1)*6)+2
    Active M (M+i) ((332*(2+1)+1)*6) ∧
    Observed (fun x y => parity (transcript (M+i) x y)) (332*(2+1)) := by
  intro i
  let n := ((332*(2+1)+1)*6)+2+i
  exact ⟨room _ i,Question.adaptive (v := 2) (query n) (transcript n)
    (questions n) (transcript_spec n) parity⟩

theorem protocol_applied : ∀ i : ℕ,
    let M := 6+2
    Active M (M+i) 6 ∧
    Observed (fun x y => parity (transcript (M+i) x y)) 0 := by
  intro i
  let n := 6+2+i
  exact ⟨room _ i,Question.protocol (boxes n) parity⟩

theorem rank_applied : ∀ i : ℕ,
    let M := 2+2
    Active M (M+i) 2 ∧
    (Matrix.of fun x y => (sign (parity (transcript (M+i) x y) 0 = 1) : ℂ)).rank ≤ 2^2 := by
  intro i
  let n := 2+2+i
  exact ⟨room _ i,Question.rank (boxes n) (fun i => parity i 0 = 1)⟩

/-- Equality of the full words imposes one constraint per input bit. -/
@[expose] def diagonal (n : ℕ) : Submodule (ZMod 2) (Word n × Word n) :=
  LinearMap.ker (LinearMap.fst (ZMod 2) (Word n) (Word n) - LinearMap.snd (ZMod 2) _ _)

private theorem affine_room :
    ∀ n ≥ 3, 4 < Fintype.card (Word n) ∧ (0 : Word n) ≠ 1 := by
  intro n h
  constructor
  · rw [TV.card]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 2 < n)
  · exact fun e => (zero_ne_one : (0 : ZMod 2) ≠ 1) (congrFun e ⟨0,by omega⟩)

theorem affine_applied :
    ∀ i : ℕ, let M := 3; 4 < Fintype.card (Word (M+i)) ∧ (0 : Word (M+i)) ≠ 1 ∧
      WalshRank.PRankOn (fun x y : Word (M+i) => sign (x = y)) 4 (1/4) := by
  intro i
  let n := 3+i
  obtain ⟨g,e⟩ := affine_room n (Nat.le_add_right _ _)
  refine ⟨g,e,?_⟩
  simpa [diagonal, LinearMap.mem_ker, sub_eq_zero] using
    Question.affine (diagonal n) (0 : Word n × Word n)

/-- The circuit parameter for depth at most two and fan-in at most four. -/
@[expose] def charge (K n : ℕ) := K*2^3*(2+Nat.clog 2 (n+1))

private theorem circuit_room (K M : ℕ) : ∃ n, Active M n ((charge K n+1)*6) := by
  obtain ⟨j,hj,h⟩ := Sample.large (6*(K*2^3)) (M+2)
  have b : 2+Nat.clog 2 (Sample.N j+1) ≤ Sample.L j := by
    have e := Nat.clog_mono_right 2 (show Sample.N j+1 ≤ 2*Sample.N j by
      unfold Sample.N Sample.K
      omega)
    unfold Sample.L scale
    omega
  have d : 6*charge K (Sample.N j) ≤ Sample.K j := by
    unfold charge
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (b.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))).trans h
  refine ⟨Sample.N j, active ?_ ?_ ?_⟩
  · unfold Sample.N Sample.K
    omega
  · unfold Sample.N Sample.K
    omega
  have cut : (charge K (Sample.N j)+1)*6 ≤ Sample.K j+6 := by omega
  exact cut.trans_lt (by unfold Sample.N Sample.K; omega)

theorem circuits_applied :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M : ℕ, ∃ n, Active M n ((charge K n+1)*6) ∧
      Observed (fun x y => parity (transcript n x y)) (charge K n) := by
  obtain ⟨K,k,h⟩ := Question.read_circuits 2 (by decide)
  refine ⟨K,k,?_⟩
  intro M
  obtain ⟨n,g⟩ := circuit_room K M
  exact ⟨n,g,h n 2 2 (by decide) (query n) (transcript n) (tree n) (transcript_spec n) parity⟩

/-- Test the level where the transcript parity is one. -/
theorem parity_level : ∀ i : ℕ,
    let M := ((32*(2+1)+1)*6)+2
    Active M (M+i) ((32*(2+1)+1)*6) ∧
    LevelTest (fun x y => sign (parity (transcript (M+i) x y) = 1)) (32*(2+1)) 6 := by
  intro i
  let n := ((32*(2+1)+1)*6)+2+i
  exact ⟨room _ i,
    @Verified.observed n 2 2 (fun x y => parity (transcript n x y)) (levels n parity) 1⟩

theorem path_level : ∀ i : ℕ,
    let M := ((332*(2+1)+1)*6)+2
    Active M (M+i) ((332*(2+1)+1)*6) ∧
    LevelTest (fun x y => sign (transcript (M+i) x y = 1)) (332*(2+1)) 6 := by
  intro i
  let n := ((332*(2+1)+1)*6)+2+i
  exact ⟨room _ i,@Verified.adaptive n 2 2 (query n) (transcript n)
    (questions n) (transcript_spec n) id 1⟩

theorem second_level : ∀ i : ℕ,
    let M := 6+2
    Active M (M+i) 6 ∧
    LevelTest (fun x y => sign ((fun _ : Fin 2 => transcript (M+i) x y 1) = (1 : Word 2))) 0 6 := by
  intro i
  let n := 6+2+i
  exact ⟨room _ i,@Verified.protocol n 2 (transcript n) (boxes n) (fun i _ => i 1) 1⟩

theorem branch_rank : ∀ i : ℕ,
    let M := 2+2
    Active M (M+i) 2 ∧
    (Matrix.of fun x y =>
      (sign (transcript (M+i) x y 0 = 1 ∧ transcript (M+i) x y 1 = 0) : ℂ)).rank ≤ 2^2 := by
  intro i
  let n := 2+2+i
  exact ⟨room _ i,@Verified.eventRank n 2 (transcript n) (boxes n) (fun i => i 0 = 1 ∧ i 1 = 0)⟩

/-- A translate disjoint from the diagonal used in the equality test. -/
theorem shifted_diagonal :
    ∀ i : ℕ, let M := 3; 4 < Fintype.card (Word (M+i)) ∧
      ((1,0) : Word (M+i) × Word (M+i)) ∉ diagonal (M+i) ∧
      EntryRank (fun x y : Word (M+i) => sign ((x,y)-(1,0) ∈ diagonal (M+i))) 4 (1/4) := by
  intro i
  let n := 3+i
  obtain ⟨g,e⟩ := affine_room n (Nat.le_add_right _ _)
  refine ⟨g,?_,@Verified.affineTest n (diagonal n) (1,0)⟩
  intro t
  rw [diagonal, LinearMap.mem_ker] at t
  exact e.symm (sub_eq_zero.mp (show (1 : Word n) - 0 = 0 from t))

theorem path_circuit :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M : ℕ, ∃ n, Active M n ((charge K n+1)*6) ∧
      Observed (transcript n) (charge K n) := by
  obtain ⟨K,k,h⟩ := Verified.circuitRank 2 (by decide)
  refine ⟨K,k,?_⟩
  intro M
  obtain ⟨n,g⟩ := circuit_room K M
  exact ⟨n,g,h n 2 2 (by decide) (query n) (transcript n) (tree n) (transcript_spec n) id⟩

end PolylogExtractors.Walk

end
