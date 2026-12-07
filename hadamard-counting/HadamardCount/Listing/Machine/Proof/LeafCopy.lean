/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Proof.Output
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# Pivot leaf copy and candidate reconstruction

The pivot search copies its rows from the stack into the pivot matrix buffer and
reconstructs each candidate entry by exact division.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions Code.Reg Code.Leaf
open scoped BigOperators

/-- Program address returning control from the leaf check to the pivot search. -/
abbrev leafReturn := Code.Leaf.returnToSearch leafAt

/-- Weakest-precondition execution predicate for the leaf-check phase with value bound `V`. -/
abbrev LeafWp (x : Instance) (V : ℕ) (c : Config) :=
  Wp listingProgram x.input V (Phase.leaf.cells x.t x.n) c

/-- Predicate asserting that `good i` holds for every index `i ≥ start`. -/
@[expose] def Passed {N : ℕ} (good : Fin N → Prop) (start : ℕ) : Prop :=
  ∀ i : Fin N, start ≤ i.val → good i

/-- Exit postcondition branching to `dst` with `post` if `good` holds, else to `bad`. -/
@[expose] def CheckExit (good : Prop) (dst bad : ℕ) (post : Config → Prop) (c : Config) : Prop :=
  (good ∧ c.pc = dst ∧ post c) ∨ (¬good ∧ c.pc = bad)

theorem checkLoop {x : Instance} {cells : Finset ℕ} {V N B loop done bad : ℕ}
    {good : Fin N → Prop} {J : ℕ → Config → Prop} {H : Config → Prop}
    (one : ∀ (i : Fin N) c, c.pc = loop → J i.val c →
      Wp listingProgram x.input V cells c fun k c' => k ≤ B ∧
        CheckExit (good i) (if i.val+1 < N then loop else done) bad (J (i.val+1)) c' ∧ H c') :
    ∀ (m i : ℕ) c, i+m+1 = N → c.pc = loop → J i c →
      Wp listingProgram x.input V cells c fun k c' =>
        k ≤ (m+1)*B ∧ CheckExit (Passed good i) done bad (J N) c' ∧ H c' := by
  intro m
  induction m with
  | zero =>
    intro i c hi hp hJ
    let j : Fin N := ⟨i, by omega⟩
    have hnext : j.val+1 = N := by dsimp [j]; omega
    refine Wp.mono (one j c hp hJ) ?_
    intro k c' h
    simp only [hnext, lt_self_iff_false, ite_false] at h
    rcases h with ⟨hk, ⟨hg, hpc, hJ'⟩ | ⟨hg, hpc⟩, hH⟩
    · refine ⟨by simpa using hk, Or.inl ⟨?_, hpc, hJ'⟩, hH⟩
      intro a ha
      have e : a = j := Fin.ext (by have := a.isLt; dsimp [j]; omega)
      exact e.symm ▸ hg
    · exact ⟨by simpa using hk, Or.inr ⟨fun e => hg (e j (by rfl)), hpc⟩, hH⟩
  | succ m ih =>
    intro i c hi hp hJ
    let j : Fin N := ⟨i, by omega⟩
    refine Wp.bind (one j c hp hJ) ?_
    intro k c' h
    have hnext : j.val+1 < N := by dsimp [j]; omega
    simp only [hnext, ite_true] at h
    rcases h with ⟨hk, ⟨hg, hpc, hJ'⟩ | ⟨hg, hpc⟩, hH⟩
    · refine Wp.mono (ih (i+1) c' (by omega) hpc hJ') ?_
      intro k' c'' h
      have hcost : k+k' ≤ (m+1+1)*B := by rw [Nat.succ_mul]; have := h.1; omega
      rcases h.2 with ⟨⟨hg',hp',hJ''⟩ | ⟨hg',hp'⟩, hH'⟩
      · refine ⟨hcost, Or.inl ⟨?_,hp',hJ''⟩,hH'⟩
        intro a ha
        by_cases he : a.val = i
        · exact (show a = j from Fin.ext he).symm ▸ hg
        · exact hg' a (by omega)
      · exact ⟨hcost, Or.inr ⟨fun e => hg' (fun a ha => e a (by omega)), hp'⟩,hH'⟩
    · refine Wp.done ⟨?_, Or.inr ⟨fun e => hg (e j (by rfl)), hpc⟩, hH⟩
      have h := Nat.le_mul_of_pos_left B (show 0 < m+1+1 by omega)
      omega

theorem phaseCandidate_notMem (x : Instance) (a : ℕ) (ha : a < candidateStart x.t x.n)
    (hb : a < 104 ∨ 128 ≤ a) : a ∉ Phase.leaf.cells x.t x.n := by
  simp only [Phase.cells, Phase.registerBounds, Phase.arrays, Finset.mem_union, Finset.mem_Ico]
  omega

theorem leafAddresses {x : Instance} {V : ℕ} (hV : writerAddressLimit x.t x.n ≤ V) :
    1024 ≤ V ∧ (candidateStart x.t x.n : ℤ) + (x.t*x.n : ℕ) ≤ V ∧
    4+x.t*x.t ≤ V ∧ (x.t : ℤ) ≤ V ∧ (x.n : ℤ) ≤ V ∧ (x.t : ℤ)*x.n ≤ V := by
  have hcap : candidateStart x.t x.n + x.t*x.n ≤ V := by
    unfold candidateStart eliminationStart
    rw [Nat.mul_assoc 4, Nat.mul_assoc 5]
    unfold writerAddressLimit at hV
    omega
  have ht : x.t ≤ V := by unfold writerAddressLimit at hV; omega
  have hn : x.n ≤ V := by unfold writerAddressLimit at hV; omega
  have htn : x.t*x.n ≤ V := by omega
  exact ⟨by unfold writerAddressLimit at hV; omega, by exact_mod_cast hcap,
    by unfold writerAddressLimit at hV; omega, by exact_mod_cast ht, by exact_mod_cast hn,
    by exact_mod_cast htn⟩

/-- Predicate asserting that integer `z` belongs to alphabet `x.D` and fits within `±x.E`. -/
@[expose] def EntryOK (x : Instance) (z : ℤ) : Prop :=
  x.D.Allows z ∧ -(x.E : ℤ) ≤ z ∧ z ≤ x.E

local notation "LeafRegs" => Finset.Ico 104 128

theorem leafRegs_subset (x : Instance) : LeafRegs ⊆ Phase.leaf.cells x.t x.n :=
  Finset.subset_union_left

local macro "leaf_fit" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (first | omega |
    (simp (disch := omega) only [inRange_cons, inRange_nil, Operand.ints_memory,
      Operand.ints_const, Operand.ints_input, Address.ints_one, Address.ints_two, Address.ints,
      Option.elim, Function.update_self, Function.update_of_ne, List.cons_append, List.nil_append,
      List.singleton_append, and_true, true_and,
      Operand.val_memory, Operand.val_const, Operand.val_input, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_singleton,
      leafRow, leafColumn, leafSum, leafPivot, leafOffset, leafX, leafY, leafRowOffset,
      leafOtherOffset, leafGramOffset, leafCoordinate, leafCells, leafNegBound,
      entryLimit, denominator, rank, candidateBase, coefficientsBase, pivotRowsBase,
      pivotMatrixBase, Phase.cells, Phase.registerBounds, Int.natCast_mul, Int.natCast_add,
      Nat.cast_ofNat, zero_add, leafReturn, leafAt_eq, $ts,*] <;>
      (first
        | omega
        | (apply Or.inl; omega)
        | (apply Or.inr; omega)
        | (repeat' apply And.intro
           all_goals first | omega |
             exact le_trans (b := (1024 : ℤ))
               (by simp only [leafReturn, leafAt_eq]; decide) (by omega))))))
local macro "leaf_norm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm [leafRow, leafColumn, leafSum, leafPivot, leafOffset, leafX, leafY,
    leafRowOffset, leafOtherOffset, leafGramOffset, leafCoordinate, leafCells, leafNegBound,
    entryLimit, denominator, rank, candidateBase, coefficientsBase, pivotRowsBase,
    pivotMatrixBase, Int.natCast_mul, Int.natCast_add, Nat.cast_ofNat, Int.natCast_succ,
    zero_add, $ts,*])

local macro "leaf_cond" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| cond [leafRow, leafColumn, leafSum, leafPivot, leafOffset, leafX, leafY,
    leafRowOffset, leafOtherOffset, leafGramOffset, leafCoordinate, leafCells, leafNegBound,
    entryLimit, denominator, rank, candidateBase, coefficientsBase, pivotRowsBase,
    pivotMatrixBase, Int.natCast_mul, Int.natCast_add, Nat.cast_ofNat, $ts,*])

local macro "leaf_assign" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
      refine Wp.assign
        (by dsimp only [reconstructRow, reconstructEntry, numeratorTerm, divideNumerator]
            repeat rw [Nat.add_assoc leafAt]
            apply leaf_placed.fetch; rfl)
        (by leaf_fit [$ts,*]) (by leaf_fit []) ?_ <;> leaf_norm [$ts,*]))
local macro "leaf_compute" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
      refine Wp.compute
        (by dsimp only [reconstructRow, reconstructEntry, numeratorTerm, divideNumerator]
            repeat rw [Nat.add_assoc leafAt]
            apply leaf_placed.fetch; rfl)
        rfl (by leaf_fit [$ts,*]) (by leaf_fit []) ?_ <;> leaf_norm [$ts,*]))
local macro "leaf_yes" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| refine Wp.jumpIf_pos
      (by dsimp only [reconstructRow, reconstructEntry, numeratorTerm, divideNumerator]
          repeat rw [Nat.add_assoc leafAt]
          apply leaf_placed.fetch; rfl)
      (by leaf_cond [$ts,*]) (by leaf_fit [$ts,*]) ?_)
local macro "leaf_no" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| refine Wp.jumpIf_neg
      (by dsimp only [reconstructRow, reconstructEntry, numeratorTerm, divideNumerator]
          repeat rw [Nat.add_assoc leafAt]
          apply leaf_placed.fetch; rfl)
      (by leaf_cond [$ts,*]) (by leaf_fit [$ts,*]) ?_)

theorem leafLabels :
    startOutput leafAt ≤ 1024 ∧ testEntry leafAt ≤ 1024 ∧ testTernary leafAt ≤ 1024 ∧
    testBound leafAt ≤ 1024 ∧ leafReturn ≤ 1024 ∧ startEntryTest leafAt ≤ 1024 ∧
    startGramTest leafAt ≤ 1024 ∧ startPivotTest leafAt ≤ 1024 ∧
    testPivotRow leafAt ≤ 1024 ∧ testPivotEntry leafAt ≤ 1024 ∧
    testGramRow leafAt ≤ 1024 ∧ testGramEntry leafAt ≤ 1024 ∧ gramTerm leafAt ≤ 1024 ∧
    compareGramEntry leafAt ≤ 1024 ∧ reconstructRow leafAt ≤ 1024 ∧
    reconstructEntry leafAt ≤ 1024 ∧ numeratorTerm leafAt ≤ 1024 ∧
    divideNumerator leafAt ≤ 1024 := by
  simp only [leafReturn, leafAt_eq]
  decide

theorem regRun_mem {x : Instance} {V k : ℕ} {c c' : Config}
    (h : Runs listingProgram x.input V LeafRegs c k c') :
    ∀ b, b < 104 ∨ 128 ≤ b → c'.mem b = c.mem b := by
  intro b hb
  apply h.mem_eq_of_notMem
  simpa only [Finset.mem_Ico,not_and_or,not_le,not_lt] using hb

/-- Partial sum of `f a` over all indices `a < k`. -/
@[expose] def prefixSum {n : ℕ} (f : Fin n → ℤ) (k : ℕ) :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), f a

theorem prefixSum_succ {n : ℕ} (f : Fin n → ℤ) (a : Fin n) :
    prefixSum f (a.val+1) = prefixSum f a.val+f a := by
  unfold prefixSum
  have he : Finset.univ.filter (fun b : Fin n => b.val < a.val+1) =
      insert a (Finset.univ.filter fun b : Fin n => b.val < a.val) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
    omega
  rw [he, Finset.sum_insert (by simp), add_comm]

theorem prefixSum_full {n : ℕ} (f : Fin n → ℤ) :
    prefixSum f n = ∑ a, f a := by
  simp [prefixSum]

theorem sum_eq_zero_of_length_zero {n : ℕ} (h : n = 0) (f : Fin n → ℤ) :
    (∑ a, f a) = 0 := by
  have : IsEmpty (Fin n) := by rw [h]; infer_instance
  simp

theorem prefixSum_le {n : ℕ} (f : Fin n → ℤ) (k : ℕ) (B : ℕ)
    (h : ∀ a, (f a).natAbs ≤ B) : (prefixSum f k).natAbs ≤ n*B := by
  unfold prefixSum
  apply (Int.natAbs_sum_le _ _).trans
  calc _ ≤ ∑ a : Fin n, (f a).natAbs := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
       _ ≤ ∑ _a : Fin n, B := Finset.sum_le_sum (fun a _ => h a)
       _ = _ := by simp

theorem dotSteps {x : Instance} {V N cost loop done : ℕ} {cells : Finset ℕ}
    {Inv : ℕ → Config → Prop}
    (one : ∀ (a : Fin N) c, c.pc = loop → Inv a.val c →
      Wp listingProgram x.input V cells c fun k d =>
        k = cost ∧ d.pc = (if a.val + 1 < N then loop else done) ∧
          Inv (a.val + 1) d ∧ PreservesRecord c d) :
    ∀ (m a : ℕ) c, a + m + 1 = N → c.pc = loop → Inv a c →
      Wp listingProgram x.input V cells c fun k d =>
        k = cost * (m + 1) ∧ d.pc = done ∧ Inv N d ∧ PreservesRecord c d := by
  intro m
  induction m with
  | zero =>
    intro a c hN hpc hI
    let i : Fin N := ⟨a, by omega⟩
    have hnext : i.val + 1 = N := by dsimp [i]; omega
    exact (one i c hpc hI).mono fun k d h => by simpa [hnext] using h
  | succ m ih =>
    intro a c hN hpc hI
    let i : Fin N := ⟨a, by omega⟩
    have hnext : i.val + 1 < N := by dsimp [i]; omega
    refine (one i c hpc hI).bind ?_
    rintro k d ⟨hk, hp, hd, hpres⟩
    have hp' : d.pc = loop := by simpa only [ite_eq_left hnext] using hp
    refine (ih (a + 1) d (by omega) hp' hd).mono ?_
    rintro l f ⟨hl, hpc', hf, hp'⟩
    exact ⟨by rw [hk, hl, Nat.mul_succ cost (m + 1), Nat.add_comm], hpc', hf, hpres.trans hp'⟩

/-- Program start address of `searchBody` in the pivot search block. -/
abbrev pivotBody := pivotSearchAt+Search.pivotStart.length
/-- Program start address of the pivot leaf-output block. -/
abbrev pivotLeaf := Search.visitLeaf pivotBody

/-- Memory cells writable while copying the `r × n` pivot matrix from the search stack. -/
@[expose] def CopyCells (r n : ℕ) : Finset ℕ :=
  (Finset.Ico 39 41 ∪ Finset.Ico 51 54 ∪ {55}) ∪
    Finset.Ico (pivotMatrixStart n) (pivotMatrixStart n+r*n)

/-- Predicate asserting that the pivot matrix buffer holds `Q` in row-major order. -/
@[expose] def PivotArray {r n : ℕ} (Q : ZMat r n) (c : Config) : Prop :=
  ∀ (i : Fin r) (j : Fin n), c.mem (pivotMatrixStart n+i.val*n+j.val) = Q i j

private def pivotLetter (n i j : ℕ) : ℕ :=
  pivotStackStart n+2*(i*n+(n-1-j))+1

/-- The packed pivot entries lie above the registers. -/
private theorem pivotLetter_ge_128 (n i j : ℕ) : 128 ≤ pivotLetter n i j := by
  unfold pivotLetter pivotStackStart; omega

/-- The pivot matrix lies below the stack, and the copy addresses fit the search word. -/
private theorem pivotCopyBounds {r n V : ℕ} (hr : r ≤ n)
    (haddr : writerAddressLimit 0 n ≤ V) :
    1024 ≤ V ∧ 2*n ≤ V ∧ r ≤ V ∧
      pivotStackStart n+2*(r*n) ≤ V ∧ pivotMatrixStart n+r*n ≤ pivotStackStart n := by
  have hmul := Nat.mul_le_mul_right n hr
  unfold writerAddressLimit at haddr
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · unfold pivotStackStart; rw [Nat.mul_assoc 2]; omega
  · unfold pivotMatrixStart pivotStackStart; change 128 + _ + _ ≤ _; rw [Nat.mul_assoc 2]; omega

local macro "copy_fit" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| fits [CopyCells, outputRow, outputRowBase, outputRowEnd, pivotMatrixAddress,
    pivotMatrixBase, trial, firstAddress, stackBase, rowCells, searchRows, zero_add, $ts,*])
local macro "copy_norm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm [outputRow, outputRowBase, outputRowEnd, pivotMatrixAddress,
    pivotMatrixBase, trial, firstAddress, stackBase, rowCells, searchRows, zero_add, $ts,*])
local macro "copy_cond" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| cond [outputRow, outputRowBase, outputRowEnd, pivotMatrixAddress,
    pivotMatrixBase, trial, firstAddress, stackBase, rowCells, searchRows, $ts,*])
private theorem pivot_fetch {k : ℕ} {ins : Instruction}
    (h : pivotSearchBlock[83 + k]? = some ins) :
    listingProgram[pivotLeaf + k]? = some ins := by
  dsimp only [pivotLeaf, pivotBody, Search.visitLeaf, Search.pivotStart, List.length]
  repeat rw [Nat.add_assoc pivotSearchAt]
  exact pivotSearch_placed.fetch h

local macro "copy_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ram_step (fetch := by
      dsimp only [Search.PivotOutput.copyRow, Search.PivotOutput.copyEntry,
        Search.PivotOutput.checkLeaf]
      repeat rw [Nat.add_assoc pivotLeaf]
      apply pivot_fetch; rfl)
    [CopyCells, outputRow, outputRowBase, outputRowEnd, pivotMatrixAddress,
      pivotMatrixBase, trial, firstAddress, stackBase, rowCells, searchRows, $ts,*])

private def CopyData {r n : ℕ} (Q : ZMat r n) (c₀ : Config) (i j : ℕ) (c : Config) : Prop :=
  c.mem outputRow = i ∧ c.mem outputRowBase = pivotStackStart n + 2*(i*n : ℕ) ∧
  c.mem outputRowEnd = pivotStackStart n + 2*(i*n : ℕ) + 2*n ∧
  c.mem rowCells = 2*n ∧ c.mem searchRows = r ∧
  c.mem firstAddress = pivotLetter n i j ∧ c.mem pivotMatrixAddress = pivotMatrixStart n+i*n+j ∧
  (∀ (a : Fin r) (b : Fin n), c.mem (pivotLetter n a.val b.val) = Q a b) ∧
  (∀ (a : Fin r) (b : Fin n), a.val*n+b.val < i*n+j →
    c.mem (pivotMatrixStart n+a.val*n+b.val) = Q a b) ∧
  c.current = c₀.current ∧ c.records = c₀.records

open Search.PivotOutput in
private theorem copyEntries (x : Instance) {r : ℕ} (Q : ZMat r x.n)
    (V : ℕ) (hr : r ≤ x.n) (hV : writerAddressLimit 0 x.n ≤ V)
    (hQ : ∀ i j, (Q i j).natAbs ≤ V) (c₀ : Config) :
    ∀ (m i j : ℕ) (c : Config), i < r → j < x.n → i*x.n+j+m+1 = r*x.n →
    c.pc = copyEntry pivotLeaf → CopyData Q c₀ i j c →
    Wp listingProgram x.input V (CopyCells r x.n) c fun k c' =>
      k ≤ 10*(m+1) ∧ c'.pc = checkLeaf pivotLeaf ∧ PivotArray Q c' ∧
      c'.current = c₀.current ∧ c'.records = c₀.records := by
  obtain ⟨hv,hn,hrV,hcap,hbase⟩ := pivotCopyBounds hr hV
  have hmin : 128 ≤ pivotMatrixStart x.n := by simp [pivotMatrixStart, pivotGramBase]
  have hdstMin (a b : ℕ) : 128 ≤ pivotMatrixStart x.n+a*x.n+b := by omega
  have hpcE : copyEntry (Search.visitLeaf (pivotSearchAt+Search.pivotStart.length)) = 503 := by
    rw [pivotSearchAt_eq]; decide
  have hpcR : copyRow (Search.visitLeaf (pivotSearchAt+Search.pivotStart.length)) = 501 := by
    rw [pivotSearchAt_eq]; decide
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i j c hi hj hm hpc h
    rcases h with ⟨hoi,hb,hend,hn2,hrs,hf,hma,hdata,hcopy,hcur,hrec⟩
    let ii : Fin r := ⟨i,hi⟩
    let jj : Fin x.n := ⟨j,hj⟩
    set z := Q ii jj with hz
    have hfit : z.natAbs ≤ V := hQ ii jj
    have haddr := rowIndex_lt hi hj
    have hrow := Nat.mul_le_mul_right x.n hi
    rw [Nat.succ_mul] at hrow
    have hfrom : pivotLetter x.n i j < pivotStackStart x.n+2*(r*x.n) := by
      unfold pivotLetter; omega
    have hto : pivotMatrixStart x.n+i*x.n+j < pivotStackStart x.n := by omega
    have hcell : c.mem (pivotLetter x.n i j) = z := hdata ii jj
    obtain ⟨pc, mem, written, records, current⟩ := c
    dsimp only at hpc hoi hb hend hn2 hrs hf hma hdata hcopy hcur hrec hcell
    subst pc
    refine Wp.load (a := pivotLetter x.n i j) (pivot_fetch (k := 7) rfl)
      (by copy_norm [hf])
      (by copy_fit [hf,hcell]) (by copy_fit []) ?_
    copy_norm [hcell]
    refine Wp.store (a := pivotMatrixStart x.n+i*x.n+j) (pivot_fetch (k := 8) rfl)
      (by copy_norm [hma,Int.natCast_add,Int.natCast_mul])
      (by copy_fit [hma,Int.natCast_add,Int.natCast_mul])
      (by copy_fit []) ?_
    copy_norm []
    have hptr : (pivotMatrixStart x.n : ℤ) + (i : ℤ)*x.n+j+1 ≤ V := by
      exact_mod_cast (show pivotMatrixStart x.n+i*x.n+j+1 ≤ V by omega)
    have hmpos : 0 ≤ (pivotMatrixStart x.n : ℤ) + (i : ℤ)*x.n+j := by positivity
    have hdst : pivotMatrixStart x.n+i*x.n+j ≠ 55 := by omega
    have hsrc : pivotMatrixStart x.n+i*x.n+j ≠ 39 := by omega
    refine Wp.compute (v := mem pivotMatrixAddress+1) (pivot_fetch (k := 9) rfl)
      (by copy_norm [hdst,Ne.symm hdst]; rfl) ?_
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self 55))) ?_
    · simp only [Operand.ints_memory,Operand.ints_const,Nat.cast_ofNat,
        pivotMatrixAddress, Function.update_of_ne (Ne.symm hdst),
        Function.update_of_ne (show 55 ≠ 40 by decide),
        List.cons_append,List.nil_append,inRange_cons,inRange_nil,and_true]
      change mem 55 = _ at hma
      rw [hma]
      exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
        ⟨by omega,by omega⟩,by omega,by omega⟩
    copy_norm [hma,hdst,Ne.symm hdst]
    refine Wp.compute (pivot_fetch (k := 10) rfl)
      rfl (by copy_fit [hf,hsrc,Ne.symm hsrc]) (by copy_fit []) ?_
    copy_norm [hf,hsrc,Ne.symm hsrc]
    have keepSource (a : Fin r) (b : Fin x.n) :
        (Function.update (Function.update mem trial z) (pivotMatrixStart x.n+i*x.n+j) z)
          (pivotLetter x.n a.val b.val) = Q a b := by
      have hge : pivotStackStart x.n ≤ pivotLetter x.n a.val b.val := by unfold pivotLetter; omega
      have h128 := pivotLetter_ge_128 x.n a.val b.val
      copy_norm [hdata]
    have extend (a : Fin r) (b : Fin x.n) (hab : a.val*x.n+b.val < i*x.n+j+1) :
        (Function.update (Function.update mem trial z) (pivotMatrixStart x.n+i*x.n+j) z)
          (pivotMatrixStart x.n+a.val*x.n+b.val) = Q a b := by
      by_cases he : a.val*x.n+b.val = i*x.n+j
      · have h1 : a.val = i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hmul := Nat.mul_le_mul_right x.n hlt
            have := b.isLt; rw [Nat.succ_mul] at hmul; omega
          · have hmul := Nat.mul_le_mul_right x.n hlt; rw [Nat.succ_mul] at hmul; omega
        have h2 : b.val = j := by rwa [h1, Nat.add_right_inj] at he
        have e1 : a = ii := Fin.ext h1
        have e2 : b = jj := Fin.ext h2
        subst a b
        simp [ii,jj,hz]
      · have hn' : pivotMatrixStart x.n+a.val*x.n+b.val ≠ pivotMatrixStart x.n+i*x.n+j := by omega
        have hn'' : pivotMatrixStart x.n+a.val*x.n+b.val ≠ trial := by change _ ≠ 40; omega
        simpa only [Function.update_of_ne hn',Function.update_of_ne hn''] using hcopy a b (by omega)
    have resume (i' j' cost : ℕ) (d : Config) (hi' : i' < r) (hj' : j' < x.n)
        (hnext : i'*x.n+j' = i*x.n+j+1) (hcost : cost ≤ 10)
        (hpc' : d.pc = copyEntry pivotLeaf) (hdata' : CopyData Q c₀ i' j' d) :
        Wp listingProgram x.input V (CopyCells r x.n) d fun k d' =>
          k+cost ≤ 10*(m+1) ∧ d'.pc = checkLeaf pivotLeaf ∧ PivotArray Q d' ∧
          d'.current = c₀.current ∧ d'.records = c₀.records := by
      have hindex := rowIndex_lt hi' hj'
      refine Wp.mono (ih (m-1) (by omega) i' j' d hi' hj' (by omega) hpc' hdata') ?_
      rintro k d' ⟨hk,hp,hd,hc,hr'⟩
      exact ⟨by omega,hp,hd,hc,hr'⟩
    by_cases hj' : j+1 < x.n
    · have hgt : (pivotStackStart x.n : ℤ) + 2*(i*x.n : ℕ) <
          (pivotLetter x.n i j : ℤ)-2 := by unfold pivotLetter; omega
      refine Wp.jumpIf_pos (pivot_fetch (k := 11) rfl)
        (by copy_cond [hb]) (by copy_fit [hb,hpcE]) ?_
      refine resume i (j+1) 5 _ hi hj' (by omega) (by decide) rfl ?_
      refine ⟨by copy_norm [hoi],by copy_norm [hb],by copy_norm [hend],
        by copy_norm [hn2],by copy_norm [hrs],?_,?_,?_,?_,hcur,hrec⟩
      · copy_norm []; unfold pivotLetter; omega
      · copy_norm [Int.natCast_add,Int.natCast_mul]; omega
      · intro a b; have h128 := pivotLetter_ge_128 x.n a.val b.val; copy_norm [keepSource]
      · intro a b hab; have ha := hdstMin a.val b.val; copy_norm []; exact extend a b (by omega)
    · have hlast : j+1 = x.n := by omega
      have hle : (pivotLetter x.n i j : ℤ)-2 ≤ pivotStackStart x.n+2*(i*x.n : ℕ) := by
        unfold pivotLetter; omega
      refine Wp.jumpIf_neg (pivot_fetch (k := 11) rfl)
        (by copy_cond [hb]) (by copy_fit [hb,hpcE]) ?_
      copy_step [hend]
      copy_step [hoi]
      by_cases hi' : i+1 < r
      · refine Wp.jumpIf_pos (pivot_fetch (k := 14) rfl)
          (by copy_cond [hrs]) (by copy_fit [hrs,hpcR]) ?_
        have hmul : (i+1)*x.n = i*x.n+x.n := Nat.succ_mul _ _
        have hnextRow := Nat.mul_le_mul_right x.n hi'
        rw [Nat.succ_mul,hmul] at hnextRow
        have hbound : (pivotStackStart x.n : ℤ)+2*(i*x.n : ℕ)+2*x.n+2*x.n ≤ V := by omega
        copy_step [hn2,hdst,hsrc]
        copy_step []
        refine resume (i+1) 0 10 _ hi' (by omega) (by rw [hmul]; omega) (by decide) rfl ?_
        refine ⟨by copy_norm [Int.natCast_add]; omega,?_,?_,
          by copy_norm [hn2],by copy_norm [hrs],?_,?_,?_,?_,hcur,hrec⟩
        · copy_norm [hmul]; omega
        · copy_norm [hmul]; omega
        · copy_norm [hmul]; unfold pivotLetter; omega
        · copy_norm [Int.natCast_add,Int.natCast_mul]; push_cast; ring_nf; omega
        · intro a b; have h128 := pivotLetter_ge_128 x.n a.val b.val; copy_norm [keepSource]
        · intro a b hab
          have ha := hdstMin a.val b.val; copy_norm []
          exact extend a b (by rw [hmul] at hab; omega)
      · refine Wp.jumpIf_neg (pivot_fetch (k := 14) rfl)
          (by copy_cond [hrs]) (by copy_fit [hrs,hpcR]) ?_
        refine Wp.done ⟨by omega, rfl, ?_, hcur, hrec⟩
        intro a b
        have hab := rowIndex_lt a.isLt b.isLt
        have heq : i*x.n+x.n = r*x.n := by rw [← Nat.succ_mul,show i.succ = r by omega]
        have ha := hdstMin a.val b.val
        copy_norm []
        exact extend a b (by omega)

open Search.PivotOutput in
private theorem pivotLeafCopy (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit 0 x.n ≤ V) (hr : P.r ≤ x.n)
    (hQ : ∀ a b, (Q a b).natAbs ≤ V)
    (c : Config) (hpc : c.pc = pivotLeaf) (hbase : c.mem stackBase = pivotStackStart x.n)
    (hqb : c.mem pivotMatrixBase = pivotMatrixStart x.n)
    (hn2 : c.mem rowCells = 2*x.n) (hrc : c.mem searchRows = P.r)
    (hd : ∀ (a : Fin P.r) (b : Fin x.n), c.mem (pivotLetter x.n a.val b.val) = Q a b) :
    Wp listingProgram x.input V (CopyCells P.r x.n) c fun k c' =>
      k ≤ 8+10*(P.r*x.n) ∧ c'.pc = leafAt ∧ PivotArray Q c' ∧ PreservesRecord c c' := by
  obtain ⟨hV,hnV,hrV,hcap,hbase'⟩ := pivotCopyBounds hr haddr
  have hqV : pivotMatrixStart x.n ≤ V := by omega
  have hpcC : checkLeaf (Search.visitLeaf (pivotSearchAt+Search.pivotStart.length)) = 511 := by
    rw [pivotSearchAt_eq]; decide
  obtain ⟨pc, mem, written, records, current⟩ := c
  dsimp only at hpc hbase hqb hn2 hrc hd
  subst pc
  ram_step (fetch := Nat.add_zero pivotLeaf ▸ pivot_fetch (k := 0) rfl)
    [CopyCells, outputRow, outputRowBase, outputRowEnd, pivotMatrixAddress,
      pivotMatrixBase, trial, firstAddress, stackBase, rowCells, searchRows, hbase]
  refine Wp.assign (pivot_fetch (k := 1) rfl) ?_
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self 55))) ?_
  · have hQb : (pivotMatrixStart x.n : ℤ) ≤ V := by exact_mod_cast hqV
    copy_fit [hqb]
  copy_norm [hqb]
  by_cases hzero : P.r = 0
  · refine Wp.jumpIf_pos (pivot_fetch (k := 2) rfl)
      (by copy_cond [hrc,hzero]) (by copy_fit [hrc,hpcC]) ?_
    refine Wp.jump (pivot_fetch (k := 15) rfl) (by rw [leafAt_eq]; omega) ?_
    refine Wp.done ⟨by omega,rfl,fun a => by have := a.isLt; omega,rfl,rfl⟩
  · refine Wp.jumpIf_neg (pivot_fetch (k := 2) rfl)
      (by copy_cond [hrc]) (by copy_fit [hrc,hpcC]) ?_
    by_cases hn : x.n = 0
    · refine Wp.jumpIf_pos (pivot_fetch (k := 3) rfl)
        (by copy_cond [hn2,hn]) (by copy_fit [hn2,hpcC]) ?_
      exact (hzero (by omega)).elim
    · refine Wp.jumpIf_neg (pivot_fetch (k := 3) rfl)
        (by copy_cond [hn2]) (by copy_fit [hn2,hpcC]) ?_
      copy_step []
      have hab : (pivotStackStart x.n : ℤ)+2*x.n ≤ V := by
        have h := Nat.le_mul_of_pos_left x.n (Nat.pos_of_ne_zero hzero)
        exact_mod_cast (show pivotStackStart x.n+2*x.n ≤ V by omega)
      copy_step [hbase,hn2]
      copy_step []
      let start := Config.mk pivotLeaf mem written records current
      refine Wp.bind (copyEntries x _ V hr haddr hQ start (P.r*x.n-1) 0 0 _
        (by omega) (by omega) (by
          have := Nat.mul_pos (Nat.pos_of_ne_zero hzero) (Nat.pos_of_ne_zero hn); simp; omega)
        rfl ?_) ?_
      · refine ⟨rfl,by copy_norm [Nat.zero_mul,Int.natCast_zero,mul_zero,hbase],
          by copy_norm [Nat.zero_mul,Int.natCast_zero,mul_zero,hbase],by copy_norm [hn2],
          by copy_norm [hrc], ?_,
          by copy_norm [Nat.zero_mul, Int.natCast_zero, zero_mul, add_zero, hqb],
          ?_,?_,rfl,rfl⟩
        · copy_norm [hbase]; unfold pivotLetter; omega
        · intro a b; have hb := pivotLetter_ge_128 x.n a.val b.val; copy_norm [hd]
        · intro a b hb; simp at hb
      · rintro k c' ⟨hk,hpc',hQ',hcur,hrec⟩
        obtain ⟨pc', mem', written', records', current'⟩ := c'
        dsimp only at hpc' hQ' hcur hrec
        subst pc'
        refine Wp.jump (pivot_fetch (k := 15) rfl) (by rw [leafAt_eq]; omega) ?_
        have hpos := Nat.mul_pos (Nat.pos_of_ne_zero hzero) (Nat.pos_of_ne_zero hn)
        exact Wp.done ⟨by omega, rfl, fun i j => hQ' i j, hcur, hrec⟩

theorem copyCell_bound {x : Instance} {P : Plan x.t} (hr : P.r ≤ x.n)
    (p : List ℕ) (hp : p.length = P.r) (a : ℕ) (ha : a ∈ CopyCells P.r x.n) :
    a ∈ (Route.pivot P).cells ∧
      a ∉ Finset.Ico (pivotStackStart x.n) (pivotStackStart x.n+2*(p.length*x.n)) := by
  have hmul := Nat.mul_le_mul_right x.n hr
  simp only [CopyCells, Route.cells, Route.rows, Route.stack, Finset.mem_union, Finset.mem_Ico,
    Finset.mem_singleton, hp] at ha ⊢
  simp only [pivotMatrixStart, pivotStackStart, pivotGramBase, Nat.mul_assoc] at ha ⊢
  omega

private theorem copy_preserves {x : Instance} {P : Plan x.t} {p : List ℕ} {V k : ℕ}
    {c c' : Config} (h : Runs listingProgram x.input V (CopyCells P.r x.n) c k c')
    (hf : SearchState (.pivot P) p c) (hp : p.length = P.r) (hc' : c'.current = []) :
    SearchState (.pivot P) p c' := by
  have hr := (Elimination.certifiedPlan_sound hf.1.1.2.2.1).2.1
  apply searchState_of_mem hf hc'
  · intro a ha
    apply h.mem_eq_of_notMem
    simp only [CopyCells, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
      pivotMatrixStart, pivotGramBase]
    omega
  · apply h.mem_eq_of_notMem
    simp only [CopyCells, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
      pivotMatrixStart, pivotGramBase]
    omega
  · intro a ha _ hq
    apply h.mem_eq_of_notMem
    have hmul := Nat.mul_le_mul_right x.n hr
    simp only [CopyCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton] at hq ⊢
    omega
  · intro a ha
    exact h.mem_eq_of_notMem (fun hmem => (copyCell_bound hr p hp a hmem).2 ha)

theorem copyCard (r n : ℕ) : (CopyCells r n).card ≤ 25+r*n := by
  unfold CopyCells
  calc _ ≤ (((Finset.Ico 39 41 ∪ Finset.Ico 51 54) ∪ {55}) : Finset ℕ).card +
      (Finset.Ico (pivotMatrixStart n) (pivotMatrixStart n+r*n)).card := Finset.card_union_le ..
       _ ≤ _ := by
        have h₁ := Finset.card_union_le (Finset.Ico 39 41 : Finset ℕ) (Finset.Ico 51 54)
        have h₂ := Finset.card_union_le
          (Finset.Ico 39 41 ∪ Finset.Ico 51 54 : Finset ℕ) ({55} : Finset ℕ)
        simp only [Nat.card_Ico, Finset.card_singleton, Nat.add_sub_cancel_left] at *
        omega

/-- Invariant holding the plan parameters, coefficients and copied pivot matrix `Q`. -/
@[expose] def NumState (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n) (c : Config) : Prop :=
  c.mem rank = P.r ∧ c.mem denominator = P.den ∧
  c.mem coefficientsBase = coefficientArrayStart x ∧ c.mem pivotMatrixBase = pivotMatrixStart x.n ∧
  (∀ (i : Fin x.t) (a : Fin P.r), c.mem (coefficientArrayStart x+i.val*P.r+a.val) = P.coeff i a) ∧
  PivotArray Q c

theorem NumState.congr {x : Instance} {P : Plan x.t} {Q : ZMat P.r x.n}
    {c c' : Config} (h : NumState x P Q c) (hm : ∀ a, a < 104 ∨ 128 ≤ a → c'.mem a = c.mem a) :
    NumState x P Q c' := by
  rcases h with ⟨hr,hd,hb,hq,hc,hQ⟩
  refine ⟨(hm rank (by decide)).trans hr, (hm denominator (by decide)).trans hd,
    (hm coefficientsBase (by decide)).trans hb, (hm pivotMatrixBase (by decide)).trans hq, ?_, ?_⟩
  · intro i a
    rw [hm _ (Or.inr (by unfold coefficientArrayStart eliminationStart; omega))]
    exact hc i a
  · intro i a
    rw [hm _ (Or.inr (by unfold pivotMatrixStart; change 128 ≤ 128 + _ + _ + _; omega))]
    exact hQ i a

theorem preparePivotLeaf (x : Instance) (P : Plan x.t) (p : List ℕ) (c : Config)
    (hpc : c.pc = Search.visitLeaf (Route.pivot P).bodyAt)
    (hf : SearchState (.pivot P) p c) (hp : p.length = P.r) :
    let r : Route x := .pivot P
    let Q := compositionMatrix r.E P.r x.n p
    (∀ a j, (Q a j).natAbs ≤ x.E) ∧
      ∃ k c', Runs listingProgram x.input (2^r.W-1) (CopyCells P.r x.n) c k c' ∧
        k ≤ 8+10*(P.r*x.n) ∧ c'.pc = leafAt ∧ SearchState r p c' ∧
          NumState x P Q c' ∧ PreservesRecord c c' := by
  let r : Route x := .pivot P
  let Q := compositionMatrix r.E P.r x.n p
  let Vr := 2^r.W-1
  have hr := (Elimination.certifiedPlan_sound hf.1.1.2.2.1).2.1
  have haddr : writerAddressLimit 0 x.n ≤ Vr := by
    apply Nat.le_sub_one_of_lt
    apply writerAddressLimit_lt_pow
    change 2*(0+x.n)+11 ≤ wordBits P.r x.n (gramBits r.gram)
    unfold wordBits coreWidth
    rw [Nat.add_mul]
    omega
  have hQr (a : Fin P.r) (j : Fin x.n) : (Q a j).natAbs ≤ r.E := by
    change (compositionMatrix r.E P.r x.n p a j).natAbs ≤ r.E
    rw [compositionMatrix_eq,decode_row]
    have h := decodeRow_bounds r.E x.n ((p.reverse[a.val]?).getD 0) j
    omega
  have hQ (a : Fin P.r) (j : Fin x.n) : (Q a j).natAbs ≤ x.E :=
    (hQr a j).trans ((clippedBound_le_clip x.D (some x.E) r.gram).trans (min_le_right _ _))
  have hEr : r.E ≤ Vr := by
    have hm := radius_le_maxEntry x.D (some x.E) r.gram
    have hpow := limit_le_pow_width (n := x.n) r.gram hm
    exact Nat.le_sub_one_of_lt ((show r.E ≤ limit r.E x.n r.gram by unfold limit; omega).trans_lt
      (hpow.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le r.W 1))))
  have hread (a : Fin P.r) (j : Fin x.n) : c.mem (pivotLetter x.n a.val j.val) = Q a j := by
    have h := hf.2.2.2.2.2.2.2.2.2.2.2 a j (by rw [hp]; exact a.isLt)
    change c.mem (pivotLetter x.n a.val j.val) = decode r.E P.r x.n p a j at h
    exact h.trans (congrFun (congrFun (compositionMatrix_eq r.E P.r x.n p) a) j).symm
  obtain ⟨k₁,c₁,hR₁,ht₁,hpc₁,hA₁,hrec₁⟩ :=
    pivotLeafCopy x P Q Vr haddr hr (fun a j => (hQr a j).trans hEr) c hpc
      hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.1 hf.1.2.1 hread
  have hf₁ := copy_preserves hR₁ hf hp (hrec₁.1.trans hf.2.1)
  have hplan := hf₁.1.1.2.2.2.1
  have he := hf₁.1.1.2.1
  have hcb : c₁.mem coefficientsBase = coefficientArrayStart x := by
    unfold coefficientArrayStart
    push_cast
    exact he.2.2.2.2.2.2.2.2.2.2.1
  have hn : NumState x P Q c₁ := by
    refine ⟨hplan.1,hplan.2.1,hcb,hf₁.2.2.2.2.2.2.2.2.2.2.1,?_,hA₁⟩
    intro i a
    have e := hplan.2.2.2.2.2 i a
    change c₁.mem ((c₁.mem coefficientsBase).toNat + P.r * i.val+a.val) = _ at e
    rw [hcb,Int.toNat_natCast,Nat.mul_comm P.r] at e
    exact e
  exact ⟨hQ,k₁,c₁,hR₁,ht₁,hpc₁,hf₁,hn,hrec₁⟩

private theorem numeratorTerms (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hrt : P.r ≤ x.t) (hrn : P.r ≤ x.n)
    (i : Fin x.t) (j : Fin x.n)
    (hc : ∀ a, (P.coeff i a).natAbs ≤ V) (hq : ∀ a, (Q a j).natAbs ≤ V)
    (hprod : ∀ a, (P.coeff i a * Q a j).natAbs ≤ V)
    (hsum : ∀ k, (prefixSum (fun a => P.coeff i a*Q a j) k).natAbs ≤ V) :
    ∀ (m a : ℕ) (c : Config), a+m+1 = P.r → c.pc = numeratorTerm leafAt →
    NumState x P Q c → c.mem leafRow = i.val → c.mem leafColumn = j.val →
    c.mem leafPivot = a → c.mem leafSum = prefixSum (fun a => P.coeff i a*Q a j) a →
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k = 10*(m+1) ∧ c'.pc = divideNumerator leafAt ∧
      c'.mem leafSum = P.numerator Q i j ∧ c'.mem leafRow = i.val ∧ c'.mem leafColumn = j.val ∧
      c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨hV,hcap,_,ht,hn,htn⟩ := leafAddresses haddr
  have hrr : (P.r : ℤ) ≤ V := by omega
  have hcb : coefficientArrayStart x + x.t*P.r ≤ candidateStart x.t x.n := by
    have h := Nat.mul_le_mul_left x.t hrt
    unfold coefficientArrayStart candidateStart
    rw [Nat.mul_assoc 4,Nat.mul_assoc 5]
    omega
  have hqb : pivotMatrixStart x.n + P.r*x.n ≤ candidateStart x.t x.n := by
    have h := Nat.mul_le_mul_right x.n hrn
    unfold pivotMatrixStart candidateStart eliminationStart
    change 128 + _ + _ ≤ _
    rw [Nat.mul_assoc 4]
    omega
  have hcbV : (coefficientArrayStart x : ℤ)+(x.t : ℤ)*P.r ≤ V := by
    exact_mod_cast (show coefficientArrayStart x+x.t*P.r ≤ V by omega)
  have hqbV : (pivotMatrixStart x.n : ℤ)+(P.r : ℤ)*x.n ≤ V := by
    exact_mod_cast (show pivotMatrixStart x.n+P.r*x.n ≤ V by omega)
  intro m a c ha hpc hM hi hj hp hs
  let Inv (a : ℕ) (c : Config) : Prop :=
    NumState x P Q c ∧ c.mem leafRow = i.val ∧ c.mem leafColumn = j.val ∧
      c.mem leafPivot = a ∧ c.mem leafSum = prefixSum (fun a => P.coeff i a * Q a j) a
  have one : ∀ (aa : Fin P.r) c, c.pc = numeratorTerm leafAt → Inv aa.val c →
      Wp listingProgram x.input V LeafRegs c fun k d =>
        k = 10 ∧
        d.pc = (if aa.val + 1 < P.r then numeratorTerm leafAt else divideNumerator leafAt) ∧
          Inv (aa.val + 1) d ∧ PreservesRecord c d := by
    intro aa c hpc hI
    obtain ⟨hM, hi, hj, hp, hs⟩ := hI
    let a := aa.val
    have ha : a = aa.val := rfl
    have hlt := aa.isLt
    change c.mem leafSum = prefixSum (fun a => P.coeff i a * Q a j) a at hs
    change c.mem leafPivot = a at hp
    have hmC := rowIndex_lt i.isLt aa.isLt
    have hmQ := rowIndex_lt aa.isLt j.isLt
    have hcV : (i.val : ℤ)*P.r+a ≤ (x.t : ℤ)*P.r := by exact_mod_cast hmC.le
    have hqV : (a : ℤ)*x.n+j.val ≤ (P.r : ℤ)*x.n := by exact_mod_cast hmQ.le
    have hcN : 0 ≤ (i.val : ℤ)*P.r := by positivity
    have hqN : 0 ≤ (a : ℤ)*x.n := by positivity
    have hcn : 132 ≤ coefficientArrayStart x+i.val*P.r+a := by
      unfold coefficientArrayStart eliminationStart; omega
    have hqn : 128 ≤ pivotMatrixStart x.n+a*x.n+j.val := by
      unfold pivotMatrixStart
      change 128 ≤ 128 + _ + _ + _
      omega
    have hc1 := hc aa
    have hq1 := hq aa
    have hprod1 := hprod aa
    have hsum0 := hsum a
    have hsum1 := hsum (a+1)
    have hsumE := prefixSum_succ (fun a => P.coeff i a*Q a j) aa
    change prefixSum _ (a+1) = prefixSum _ a + _ at hsumE
    rw [hsumE] at hsum1
    have hC := hM.2.2.2.2.1 i aa
    have hQ := hM.2.2.2.2.2 aa j
    change c.mem (coefficientArrayStart x + i.val*P.r+a) = P.coeff i aa at hC
    change c.mem (pivotMatrixStart x.n + a*x.n+j.val) = Q aa j at hQ
    have hR := hM.1
    have hCb := hM.2.2.1
    have hQb := hM.2.2.2.1
    cases c with
    | mk pc mem written records current =>
      dsimp only at hpc hC hQ hR hCb hQb hi hj hp hs
      subst pc
      leaf_compute [hi,hR]
      leaf_compute [hp]
      refine Wp.load (a := coefficientArrayStart x+i.val*P.r+a) (leaf_placed.fetch (i := 9) rfl)
        (by leaf_norm [hCb]; ring) (by leaf_fit [hCb,hC]) (by leaf_fit []) ?_
      leaf_norm [hC]
      leaf_compute [hp,Instance.input,inputArray_width]
      leaf_compute [hj]
      refine Wp.load (a := pivotMatrixStart x.n+a*x.n+j.val) (leaf_placed.fetch (i := 12) rfl)
        (by leaf_norm [hQb]; ring) (by leaf_fit [hQb,hQ]) (by leaf_fit []) ?_
      leaf_norm [hQ]
      leaf_compute []
      leaf_compute [hs]
      leaf_compute [hp]
      have hInv : ∀ d : Config,
          (∀ b, b < 104 ∨ 128 ≤ b → d.mem b = mem b) →
          d.mem leafRow = i.val → d.mem leafColumn = j.val → d.mem leafPivot = a + 1 →
          d.mem leafSum = prefixSum (fun a => P.coeff i a * Q a j) (a + 1) →
          Inv (a + 1) d := by
        intro d ht hi' hj' hp' hs'
        exact ⟨hM.congr ht, hi', hj', hp', hs'⟩
      by_cases hm : a + 1 < P.r
      case' pos => leaf_yes [hR]
      case' neg => leaf_no [hR]
      all_goals
        apply Wp.done
        refine ⟨by omega, ?_, ?_, rfl, rfl⟩
        · rw [← ha]
          simp only [hm, ite_true, ite_false]
        · apply hInv
          · intro b hb; leaf_norm []
          · leaf_norm [hi]
          · leaf_norm [hj]
          · leaf_norm []
          · leaf_norm []; exact hsumE.symm
  refine (dotSteps one m a c ha hpc ⟨hM, hi, hj, hp, hs⟩).mono ?_
  rintro k d ⟨hk,hpc',⟨_,hi',hj',_,hs'⟩,hcur,hrec⟩
  rw [prefixSum_full] at hs'
  exact ⟨hk,hpc',hs',hi',hj',hcur,hrec⟩

/-- Predicate asserting that the first `k` row-major entries of `A` are stored in memory. -/
@[expose] def CandidatePrefix {x : Instance} (A : ZMat x.t x.n) (k : ℕ) (c : Config) : Prop :=
  ∀ (i : Fin x.t) (j : Fin x.n), i.val*x.n+j.val < k →
    c.mem (candidateStart x.t x.n+i.val*x.n+j.val) = A i j

private theorem candidatePrefix_store {x : Instance} {A : ZMat x.t x.n} {c : Config}
    (i : Fin x.t) (j : Fin x.n) (h : CandidatePrefix A (i.val*x.n+j.val) c) :
    CandidatePrefix A (i.val*x.n+j.val+1)
      (c.write (candidateStart x.t x.n+i.val*x.n+j.val) (A i j)) := by
  intro a b hab
  by_cases he : a.val*x.n+b.val = i.val*x.n+j.val
  · have hi : a.val = i.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hmul := Nat.mul_le_mul_right x.n hlt
        have := b.isLt
        rw [Nat.succ_mul] at hmul
        omega
      · have hmul := Nat.mul_le_mul_right x.n hlt
        have := j.isLt
        rw [Nat.succ_mul] at hmul
        omega
    have hj : b.val = j.val := by rwa [hi, Nat.add_right_inj] at he
    rw [show a = i from Fin.ext hi, show b = j from Fin.ext hj]
    simp [Config.write]
  · have hn : candidateStart x.t x.n+a.val*x.n+b.val ≠ candidateStart x.t x.n+i.val*x.n+j.val :=
      by omega
    exact (Function.update_of_ne hn _ _).trans (h a b (by omega))

/-- Exact divisibility condition for reconstructing candidate entry `(i, j)`. -/
@[expose] def ExactCell {x : Instance} (P : Plan x.t) (Q : ZMat P.r x.n)
    (i : Fin x.t) (j : Fin x.n) : Prop :=
  P.den * P.candidate Q i j = P.numerator Q i j

private theorem divideCell (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hdpos : 0 < P.den)
    (i : Fin x.t) (j : Fin x.n)
    (hden : P.den.natAbs ≤ V) (hsum : (P.numerator Q i j).natAbs ≤ V)
    (hquot : (P.candidate Q i j).natAbs ≤ V)
    (hprod : (P.den * P.candidate Q i j).natAbs ≤ V)
    (c : Config) (hpc : c.pc = divideNumerator leafAt) (hD : c.mem denominator = P.den)
    (hi : c.mem leafRow = i.val) (hj : c.mem leafColumn = j.val)
    (hs : c.mem leafSum = P.numerator Q i j) (hb : c.mem candidateBase = candidateStart x.t x.n)
    (hf : CandidatePrefix (P.candidate Q) (i.val*x.n+j.val) c) :
    LeafWp x V c fun k c' => k ≤ 8 ∧
      CheckExit (ExactCell P Q i j)
        (if j.val+1 < x.n then reconstructEntry leafAt else leafAt+25) leafReturn
        (fun c' => CandidatePrefix (P.candidate Q) (i.val*x.n+j.val+1) c' ∧
          c'.mem leafRow = i.val ∧ c'.mem leafColumn = j.val+1) c' ∧
      c'.current = c.current ∧ c'.records = c.records := by
  classical
  obtain ⟨hV,hcap,_,ht,hn,htn⟩ := leafAddresses haddr
  have hloc := rowIndex_lt i.isLt j.isLt
  have he : P.numerator Q i j / P.den = P.candidate Q i j := rfl
  have hdn := ne_of_gt hdpos
  obtain ⟨pc, mem, written, records, current⟩ := c
  dsimp only at hpc hD hi hj hs hb hf
  subst pc
  refine Wp.compute (v := P.candidate Q i j) (leaf_placed.fetch (i := 17) rfl)
    (by simp [ArithOp.apply, hD, hs, hdn, he]) (by leaf_fit [hD,hs]) (by leaf_fit []) ?_
  leaf_norm []
  leaf_compute [hD]
  by_cases hex : ExactCell P Q i j
  swap
  · have hn : P.den * P.candidate Q i j ≠ P.numerator Q i j := hex
    leaf_yes [hs]
    exact Wp.done ⟨by decide,Or.inr ⟨hex,rfl⟩,rfl,rfl⟩
  · have heq : P.den * P.candidate Q i j = P.numerator Q i j := hex
    leaf_no [hs]
    leaf_compute [hi, Instance.input,inputArray_width]
    leaf_compute [hj]
    have ha : 132 ≤ candidateStart x.t x.n+i.val*x.n+j.val := by
      unfold candidateStart eliminationStart; omega
    have hin : candidateStart x.t x.n+i.val*x.n+j.val ∈ Phase.leaf.cells x.t x.n := by
      apply Finset.mem_union_right
      simp only [Phase.arrays,fullStackStart,Finset.mem_Ico]
      omega
    refine Wp.store (a := candidateStart x.t x.n+i.val*x.n+j.val)
      (leaf_placed.fetch (i := 22) rfl)
      (by leaf_norm [hb]; ring) (by leaf_fit [hb]) hin ?_
    leaf_norm []
    have hj' : Function.update
        (Function.update (Function.update (Function.update mem 109 (P.candidate Q i j))
          110 (P.den*P.candidate Q i j)) 108 ((i.val:ℤ)*x.n+j.val))
        (candidateStart x.t x.n+i.val*x.n+j.val) (P.candidate Q i j) 105 = j.val := by
      leaf_norm [hj]
    leaf_compute [hj, hj']
    refine Wp.jumpIf (leaf_placed.fetch (i := 24) rfl)
      (by leaf_fit [Instance.input,inputArray_width]) ?_
    apply Wp.done
    refine ⟨by decide, Or.inl ⟨hex, ?_, ?_, ?_, ?_⟩,rfl,rfl⟩
    · leaf_norm [Instance.input,inputArray_width,Comparison.holds]
      have e : ((j.val : ℤ)+1 < x.n) ↔ j.val+1 < x.n := by exact_mod_cast Iff.rfl
      simp only [decide_eq_true_eq,e]
    · have hh := candidatePrefix_store i j hf
      intro a b hab
      have hbound : 132 ≤ candidateStart x.t x.n+a.val*x.n+b.val := by
        unfold candidateStart eliminationStart; omega
      leaf_norm []
      by_cases hSame :
          candidateStart x.t x.n+a.val*x.n+b.val = candidateStart x.t x.n+i.val*x.n+j.val
      · simp only [hSame, Function.update_self]
        simpa only [Config.write,hSame,Function.update_self] using hh a b hab
      · simp only [Function.update_of_ne hSame]
        have hl : a.val*x.n+b.val < i.val*x.n+j.val := by omega
        leaf_norm []
        exact hf a b hl
    · leaf_norm [hi]
    · leaf_norm []

/-- Bound `V` covering all values and partial sums used during candidate reconstruction. -/
@[expose] def ReconstructionFit (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n) (V : ℕ) : Prop :=
  P.den.natAbs ≤ V ∧
  (∀ i a, (P.coeff i a).natAbs ≤ V) ∧ (∀ a j, (Q a j).natAbs ≤ V) ∧
  (∀ i a j, (P.coeff i a*Q a j).natAbs ≤ V) ∧
  (∀ i j k, (prefixSum (fun a => P.coeff i a*Q a j) k).natAbs ≤ V) ∧
  (∀ i j, (P.candidate Q i j).natAbs ≤ V) ∧
  (∀ i j, (P.den * P.candidate Q i j).natAbs ≤ V)

/-- Column-loop invariant at entry `(i, j)` during candidate matrix reconstruction. -/
@[expose] def ReconstructionInv (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (c₀ : Config) (i : Fin x.t) (j : ℕ) (c : Config) : Prop :=
  NumState x P Q c ∧ c.mem candidateBase = candidateStart x.t x.n ∧
  c.mem leafRow = i.val ∧ c.mem leafColumn = j ∧
  CandidatePrefix (P.candidate Q) (i.val*x.n+j) c ∧ PreservesRecord c₀ c

theorem numState_of_leafRun {x : Instance} {P : Plan x.t} {Q : ZMat P.r x.n}
    {V k : ℕ} {c c' : Config} (h : Runs listingProgram x.input V (Phase.leaf.cells x.t x.n) c k c')
    (hs : NumState x P Q c) (hrt : P.r ≤ x.t) (hrn : P.r ≤ x.n) :
    NumState x P Q c' := by
  have keep (a : ℕ) (ha : a < candidateStart x.t x.n) (hb : a < 104 ∨ 128 ≤ a) :
      c'.mem a = c.mem a := h.mem_eq_of_notMem (phaseCandidate_notMem x a ha hb)
  have keepReg (a : ℕ) (ha : a < 104) : c'.mem a = c.mem a :=
    keep a (by unfold candidateStart eliminationStart; omega) (.inl ha)
  rcases hs with ⟨hR,hD,hC,hQ,hcoeff,hq⟩
  refine ⟨(keepReg _ (by decide)).trans hR,(keepReg _ (by decide)).trans hD,
    (keepReg _ (by decide)).trans hC,(keepReg _ (by decide)).trans hQ,?_ ,?_⟩
  · intro i a
    have hi := rowIndex_lt i.isLt a.isLt
    have hmul := Nat.mul_le_mul_left x.t hrt
    rw [keep _ (by unfold coefficientArrayStart candidateStart
                   rw [Nat.mul_assoc 4, Nat.mul_assoc 5]; omega)
      (.inr (by unfold coefficientArrayStart eliminationStart; omega))]
    exact hcoeff i a
  · intro a j
    have hi := rowIndex_lt a.isLt j.isLt
    have hmul := Nat.mul_le_mul_right x.n hrn
    rw [keep _ (by
      unfold pivotMatrixStart candidateStart eliminationStart
      change 128+_+_+_ < _
      rw [Nat.mul_assoc 4]
      omega) (.inr (by unfold pivotMatrixStart; change 128 ≤ 128+_+_+_; omega))]
    exact hq a j

theorem numeratorForCell (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hrt : P.r ≤ x.t) (hrn : P.r ≤ x.n)
    (hf : ReconstructionFit x P Q V)
    (i : Fin x.t) (c₀ : Config) (j : Fin x.n) (c : Config)
    (hpc : c.pc = reconstructEntry leafAt) (h : ReconstructionInv x P Q c₀ i j.val c) :
    LeafWp x V c fun k v => k ≤ 3 + 10 * P.r ∧ v.pc = divideNumerator leafAt ∧
      ReconstructionInv x P Q c₀ i j.val v ∧ v.mem leafSum = P.numerator Q i j := by
  classical
  obtain ⟨hv, hcap, _, ht, hn, htn⟩ := leafAddresses haddr
  rcases h with ⟨hM,hb,hi,hj,hpre,hout⟩
  have hR := hM.1
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hR hb hi hj
    subst pc
    leaf_assign []
    leaf_assign []
    have stay : ∀ (p : ℕ) (a : ℕ), a < 104 ∨ 128 ≤ a →
        (Function.update (Function.update mem leafSum 0) leafPivot p) a = mem a := by
      intro p a ha
      leaf_norm []
    by_cases hr0 : P.r = 0
    · leaf_yes [hR,hr0]
      refine Wp.done ⟨by omega, rfl, ⟨hM.congr (fun b hb => by leaf_norm []), by leaf_norm [hb],
        by leaf_norm [hi], by leaf_norm [hj], ?_, ⟨hout.1, hout.2⟩⟩, ?_⟩
      · intro a b hab
        have ha : 132 ≤ candidateStart x.t x.n+a.val*x.n+b.val := by
          unfold candidateStart eliminationStart
          omega
        leaf_norm []
        exact hpre a b hab
      · change (0 : ℤ) = ∑ a : Fin P.r, P.coeff i a*Q a j
        exact (sum_eq_zero_of_length_zero hr0 _).symm
    · leaf_no [hR]
      refine wp_bind_run (leafRegs_subset x) (numeratorTerms x P Q V haddr hrt hrn i j
        (hf.2.1 i) (fun a => hf.2.2.1 a j) (fun a => hf.2.2.2.1 i a j) (hf.2.2.2.2.1 i j)
        (P.r-1) 0 _ (by omega) rfl
        (hM.congr (fun b hb => by leaf_norm []))
        (by leaf_norm [hi]) (by leaf_norm [hj]) rfl (by simp [prefixSum])) ?_
      rintro k c' hr ⟨hk,hpc',hs,hi',hj',hc',hr'⟩
      have keep (b : ℕ) (hb : b < 104 ∨ 128 ≤ b) : c'.mem b = mem b := by
        rw [regRun_mem hr b hb]
        exact stay 0 b hb
      have hf' : ReconstructionInv x P Q c₀ i j.val c' := by
        refine ⟨hM.congr keep, (keep _ (by decide)).trans hb, hi', hj', ?_,
          hc'.trans hout.1, hr'.trans hout.2⟩
        intro a b hab
        rw [keep _ (.inr (by unfold candidateStart eliminationStart; omega))]
        exact hpre a b hab
      rw [Nat.sub_add_cancel (by omega : 1 ≤ P.r)] at hk
      exact Wp.done ⟨by omega, hpc', hf', hs⟩

theorem reconstructColumnStep (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hrt : P.r ≤ x.t) (hrn : P.r ≤ x.n)
    (hden : 0 < P.den) (hf : ReconstructionFit x P Q V)
    (i : Fin x.t) (c₀ : Config) (j : Fin x.n) (c : Config)
    (hpc : c.pc = reconstructEntry leafAt) (h : ReconstructionInv x P Q c₀ i j.val c) :
    LeafWp x V c fun k c' => k ≤ 11+10*P.r ∧ CheckExit (ExactCell P Q i j)
      (if j.val+1 < x.n then reconstructEntry leafAt else leafAt+25) leafReturn
      (ReconstructionInv x P Q c₀ i (j.val+1)) c' ∧ PreservesRecord c₀ c' := by
  classical
  obtain ⟨k, v, hv, hk, hp, ⟨hM, hb, hi, hj, hpre, hout⟩, hs⟩ :=
    numeratorForCell x P Q V haddr hrt hrn hf i c₀ j c hpc h
  have hsum : (P.numerator Q i j).natAbs ≤ V := by
    have h := hf.2.2.2.2.1 i j P.r
    rwa [prefixSum_full] at h
  obtain ⟨l, e, he, hl, hcase, hrec⟩ :=
    divideCell x P Q V haddr hden i j hf.1 hsum (hf.2.2.2.2.2.1 i j)
      (hf.2.2.2.2.2.2 i j) v hp hM.2.1 hi hj hs hb hpre
  have hR : PreservesRecord c₀ e := ⟨hrec.1.trans hout.1,hrec.2.trans hout.2⟩
  refine ⟨k + l, e, hv.trans he, by omega, ?_, hR⟩
  rcases hcase with ⟨hpass, hpc', hpre', hrow, hcol⟩ | ⟨hfail, hpc'⟩
  · refine Or.inl ⟨hpass, hpc', numState_of_leafRun he hM hrt hrn, ?_, hrow, hcol, hpre', hR⟩
    rw [he.mem_eq_of_notMem (phaseCandidate_notMem _ candidateBase
      (by change 69 < _; unfold candidateStart eliminationStart; omega) (.inl (by decide)))]
    exact hb
  · exact Or.inr ⟨hfail, hpc'⟩

/-- Row-loop invariant at row `i` during candidate matrix reconstruction. -/
@[expose] def ReconstructRowInv (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (c₀ : Config) (i : ℕ) (c : Config) : Prop :=
  NumState x P Q c ∧ c.mem candidateBase = candidateStart x.t x.n ∧ c.mem leafRow = i ∧
  CandidatePrefix (P.candidate Q) (i*x.n) c ∧ PreservesRecord c₀ c

theorem reconstructRowStep (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hrt : P.r ≤ x.t) (hrn : P.r ≤ x.n)
    (hden : 0 < P.den) (hn : 0 < x.n) (hf : ReconstructionFit x P Q V)
    (c₀ : Config) (i : Fin x.t) (c : Config) (hpc : c.pc = reconstructRow leafAt)
    (h : ReconstructRowInv x P Q c₀ i.val c) :
    LeafWp x V c fun k c' => k ≤ 3+x.n*(11+10*P.r) ∧ CheckExit (∀ j, ExactCell P Q i j)
      (if i.val+1 < x.t then reconstructRow leafAt else startPivotTest leafAt) leafReturn
      (ReconstructRowInv x P Q c₀ (i.val+1)) c' ∧ PreservesRecord c₀ c' := by
  classical
  obtain ⟨hv,_,_,ht,_,_⟩ := leafAddresses haddr
  rcases h with ⟨hM,hb,hi,hpre,hout⟩
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hb hi
    subst pc
    leaf_assign []
    refine Wp.bind (checkLoop (J := ReconstructionInv x P Q c₀ i)
      (reconstructColumnStep x P Q V haddr hrt hrn hden hf i c₀)
      (x.n-1) 0 _ (by omega) rfl ?_) ?_
    · refine ⟨hM.congr (fun b hb => by leaf_norm []),by leaf_norm [hb],
        by leaf_norm [hi],rfl,?_,⟨hout.1,hout.2⟩⟩
      intro a b hab
      have hlim : 132 ≤ candidateStart x.t x.n+a.val*x.n+b.val := by
        unfold candidateStart eliminationStart
        omega
      leaf_norm []
      exact hpre a b (by omega)
    · intro k c' h
      have hk := h.1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ x.n)] at hk
      rcases h.2 with ⟨⟨hpass,hpc',hM',hb',hi',_,hpre',_⟩ | ⟨hfail,hpc'⟩, hrec⟩
      · cases c' with
        | mk pc' mem' written' records' current' =>
          dsimp only at hpc' hi' hb'
          subst pc'
          leaf_compute [hi']
          refine Wp.jumpIf (leaf_placed.fetch (i := 26) rfl)
            (by leaf_fit [Instance.input,inputArray_height]) ?_
          apply Wp.done
          refine ⟨by omega,Or.inl ⟨fun j => hpass j (Nat.zero_le _),?_,
            hM'.congr (fun b hb => by leaf_norm []),
            by leaf_norm [hb'], by leaf_norm [], ?_, hrec⟩, hrec⟩
          · leaf_norm [Comparison.holds,Instance.input,inputArray_height]
            have e : ((i.val : ℤ)+1 < x.t) ↔ i.val+1 < x.t := by exact_mod_cast Iff.rfl
            simp only [decide_eq_true_eq,e]
          · intro a b hab
            have hlim : 132 ≤ candidateStart x.t x.n+a.val*x.n+b.val := by
              unfold candidateStart eliminationStart
              omega
            leaf_norm []
            exact hpre' a b (by rwa [Nat.succ_mul] at hab)
      · exact Wp.done ⟨by omega,Or.inr ⟨fun e => hfail (fun j _ => e j),hpc'⟩,hrec⟩

/-- Bound `V` covering entries, products, partial dot products and Gram entries of `A`. -/
@[expose] def GramFit (x : Instance) (A : ZMat x.t x.n) (V : ℕ) : Prop :=
  (∀ i a, (A i a).natAbs ≤ V) ∧
  (∀ i j a, (A i a*A j a).natAbs ≤ V) ∧
  (∀ i j k, (prefixSum (fun a => A i a*A j a) k).natAbs ≤ V) ∧
  (∀ i j, (x.G i j).natAbs ≤ V)

theorem leafFit (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (hP : x.elimination.plan = some P) (hQ : ∀ a j, (Q a j).natAbs ≤ x.E) :
    let W := Leaf.leafWordBits x.t x.n x.b x.bc
    ReconstructionFit x P Q (2^W-1) ∧ GramFit x (P.candidate Q) (2^W-1) ∧ x.E ≤ 2^W-1 := by
  intro W
  let S := x.t+x.n+2
  let C := 2^x.bc
  let B := 2^x.b
  let U := Leaf.valueCap x.t x.n x.b x.bc
  let L := Leaf.leafLimit x.t x.n x.b x.bc
  have hC : 1 ≤ C := Nat.one_le_pow _ _ (by decide)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hU : U = S*((C+1)*(B+1)) := by unfold U Leaf.valueCap S C B; ring
  have hL : L = S*(U*U) := by unfold L Leaf.leafLimit S U; ring
  have hV : L ≤ 2^W-1 := by
    have h := (Leaf.leafLimit_fits x.t x.n x.b x.bc).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le W 1))
    exact Nat.le_sub_one_of_lt h
  have hCU : C ≤ U := by
    rw [hU]
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ hS))
  have hBU : B ≤ U := by
    rw [hU]
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ hS))
  have hU1 : 1 ≤ U := hB.trans hBU
  have hUL : U ≤ L := by
    rw [hL]; exact (Nat.le_mul_of_pos_right U hU1).trans (Nat.le_mul_of_pos_left _ hS)
  have hU2L : U*U ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left _ hS
  have hCBU : C*B ≤ U := by
    rw [hU]
    exact (Nat.mul_le_mul (Nat.le_succ C) (Nat.le_succ B)).trans (Nat.le_mul_of_pos_left _ hS)
  have hG : maxEntry x.G ≤ B := by
    have h := Nat.le_pow_clog (b := 2) (by decide) (2+maxEntry x.G)
    change 2+maxEntry x.G ≤ B at h
    omega
  have hE : x.E ≤ B := (radius_le_maxEntry x.D x.B x.G).trans hG
  have hcert := Elimination.certifiedPlan_sound hP
  obtain ⟨hden,hcoef⟩ := Elimination.certifiedPlan_width hP
  have hP' : P.r ≤ S := hcert.2.1.trans (by dsimp [S]; omega)
  have hprod (i : Fin x.t) (a : Fin P.r) (j : Fin x.n) :
      (P.coeff i a * Q a j).natAbs ≤ C*B := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hcoef i a) ((hQ a j).trans hE)
  have hsum (i : Fin x.t) (j : Fin x.n) (k : ℕ) :
      (prefixSum (fun a => P.coeff i a*Q a j) k).natAbs ≤ U := by
    apply (prefixSum_le _ _ (C*B) (fun a => hprod i a j)).trans
    rw [hU]
    exact Nat.mul_le_mul hP' (Nat.mul_le_mul (Nat.le_succ C) (Nat.le_succ B))
  have hcand (i : Fin x.t) (j : Fin x.n) : (P.candidate Q i j).natAbs ≤ U := by
    have h := hsum i j P.r
    rw [prefixSum_full] at h
    exact (Int.natAbs_ediv_le_natAbs ..).trans h
  have hGprod (i j : Fin x.t) (a : Fin x.n) :
      (P.candidate Q i a * P.candidate Q j a).natAbs ≤ U*U := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hcand i a) (hcand j a)
  have hGsum (i j : Fin x.t) (k : ℕ) :
      (prefixSum (fun a => P.candidate Q i a*P.candidate Q j a) k).natAbs ≤ L := by
    apply (prefixSum_le _ _ (U*U) (fun a => hGprod i j a)).trans
    rw [hL]
    exact Nat.mul_le_mul_right _ (by dsimp [S]; omega)
  have hUF := hUL.trans hV
  have hCF := hCU.trans hUF
  have hBF := hBU.trans hUF
  have hEF := hE.trans hBF
  refine ⟨⟨hden.trans hCF,fun i a => (hcoef i a).trans hCF,fun a j => (hQ a j).trans hEF,
    fun i a j => (hprod i a j).trans (hCBU.trans hUF),fun i j k => (hsum i j k).trans hUF,
    fun i j => (hcand i j).trans hUF,?_⟩,
    ⟨fun i j => (hcand i j).trans hUF, fun i j a => (hGprod i j a).trans (hU2L.trans hV),
      fun i j k => (hGsum i j k).trans hV, fun i j => (entry_le x.G i j).trans (hG.trans hBF)⟩,hEF⟩
  intro i j
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul (hden.trans hCU) (hcand i j)).trans (hU2L.trans hV)

end HadamardCount.Listing.Machine
