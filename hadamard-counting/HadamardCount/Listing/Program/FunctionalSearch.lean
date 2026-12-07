/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.Accounting
public import HadamardCount.Listing.Meter.Resources
public import HadamardCount.Listing.Meter.SearchCost

/-!
# Depth-first search with the row scan

`run` is the depth-first search over rows in which, at each passing prefix, the row scan
`scanRow` produces the next rows: the radix codes whose squared norm is the next diagonal
entry of `G`, found with pruning by the remaining squared norm. Only those children are
visited, and a skipped child would fail the prefix test (`accepted_rowNormSq`). Every
visited child is charged, also when the prefix test rejects it. `run_spec` shows that `run`
outputs what the plain search outputs, that its work is at most `workFactor n` times the
work of the plain search, and that its peak space is at most `spaceFactor n` times the peak
of the plain search. `rows` runs it from the empty prefix.
-/

public section


namespace HadamardCount.Listing.Search
open Instructions RowScan

/-- Next diagonal target entry `G[p.length, p.length]` for prefix `p`, or `0` if
`m ≤ p.length`. -/
@[expose] def nextTarget {m : ℕ} (G : ZMat m m) (p : List ℕ) : ℤ :=
  if h : p.length<m then G ⟨p.length,h⟩ ⟨p.length,h⟩ else 0

theorem accepted_rowNormSq {m E n x : ℕ} {D : Alphabet} {G : ZMat m m} {p : List ℕ}
    (h : prefixTestPasses E n D G (x::p)=true) : rowNormSq E n x=nextTarget G p := by
  rw [prefixTestPasses_eq] at h
  have hv : valid E n D G (x::p) := of_decide_eq_true h
  have hm : p.length<m := by have := hv.1; simpa using this
  let i : Fin m := ⟨p.length,hm⟩
  have hi : i.val < (x::p).length := by simp [i]
  have hz := hv.2.2.2 i i hi hi
  rw [Counting.rowGram_diag] at hz
  have hcode : ((x::p).reverse[p.length]?).getD 0=x := by
    rw [←wordAt_eq]; simp [wordAt]
  simpa [nextTarget,hm,i,decode_row,hcode,rowNormSq] using hz

private theorem scan_output {σ : Type} (f : ℕ → MeteredSearch σ → MeteredSearch σ) (g :
    ℕ → σ → σ)
    (h : ∀ i a, (f i a).outputState=g i a.outputState) (k : ℕ) (a : MeteredSearch σ) :
    (scan f k a).outputState=scan g k a.outputState := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact (ih (f k a)).trans (by rw [h]; rfl)

private theorem scan_spent {σ : Type} (f : ℕ → MeteredSearch σ → MeteredSearch σ)
    (w : ℕ → ℕ) (L F k : ℕ) (h : ∀ i<k, ∀ a, (f i a).spent+F≤a.spent+L*w i)
    (a : MeteredSearch σ) :
    (scan f k a).spent+k*F ≤ a.spent+L*(∑ i∈Finset.range k,w i) := by
  induction k generalizing a with
  | zero => simp [scan]
  | succ k ih =>
    have h₁ := ih (fun i hi => h i (by omega)) (f k a)
    have h₂ := h k (by omega) a
    change (scan f k (f k a)).spent+(k+1)*F ≤ _
    rw [Nat.succ_mul,Finset.sum_range_succ,Nat.mul_add]
    omega

private theorem scan_high {σ : Type} (f : ℕ → MeteredSearch σ → MeteredSearch σ)
    (U k : ℕ) (h : ∀ i<k, ∀ a, a.high≤U → (f i a).high≤U)
    (a : MeteredSearch σ) (ha : a.high≤U) : (scan f k a).high≤U := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih => exact ih (fun i hi => h i (by omega)) _ (h k (by omega) a ha)

/-- The word instructions charged to read the next diagonal entry of `G`: a pass over the
prefix and the address calculation in the dense array. -/
@[expose] def diagonalAccess (p : List ℕ) : ℕ := 8*(p.length+2)
/-- Multiplicative work factor relating the pruned row-scan search `run` to plain `search`. -/
@[expose] def workFactor (n : ℕ) : ℕ := 9+2*scanFactor n
/-- Multiplicative space factor relating the pruned row-scan search `run` to plain `search`. -/
@[expose] def spaceFactor (n : ℕ) : ℕ := 1+20*(n+1)

/-- Metered depth-first search that uses `scanRow` to visit only child rows matching the next
diagonal squared norm of `G`. -/
@[expose] def run {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) {σ : Type}
    (emit : List ℕ → σ → σ) : ℕ → List ℕ → σ → MeteredSearch σ
  | 0,p,s =>
      ⟨if prefixTestPasses E n D G p then emit p s else s,
        charge m n D p, stackFrameWords m n D p⟩
  | d+1,p,s =>
      if prefixTestPasses E n D G p then
        let it := scanRow E (addChild (fun i a => run E n D G emit d (i::p) a))
          n 0 (nextTarget G p) ⟨s,charge m n D p+diagonalAccess p,0⟩
        ⟨it.outputState.outputState, it.ops + it.outputState.spent,
          stackFrameWords m n D p + it.peak + it.outputState.high⟩
      else ⟨s,charge m n D p,stackFrameWords m n D p⟩

theorem run_spec {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) {σ : Type}
    (emit : List ℕ → σ → σ) (d : ℕ) (p : List ℕ) (s : σ) :
    (run E n D G emit d p s).outputState =
      search ((radix E)^n) (prefixTestPasses E n D G) emit d p s ∧
      (run E n D G emit d p s).spent+2*scanFactor n ≤ workFactor n*work ((radix E)^n)
        (prefixTestPasses E n D G) (charge m n D) d p ∧
      (run E n D G emit d p s).high ≤ spaceFactor n*peak ((radix E)^n)
        (prefixTestPasses E n D G) (stackFrameWords m n D) d p := by
  let q := (radix E)^n
  let ok := prefixTestPasses E n D G
  let c := charge m n D
  let f := stackFrameWords m n D
  let F := 2*scanFactor n
  let H := 20*(n+1)
  let L := workFactor n
  let V := spaceFactor n
  have localT (p : List ℕ) : c p+diagonalAccess p+F ≤ L*c p := by
    have hc : p.length+2 ≤ c p := by dsimp [c,charge]; omega
    have hF : F ≤ F*c p := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [L,workFactor,diagonalAccess]; change _ ≤ (9+F)*c p
    rw [Nat.add_mul]; omega
  have localS (p : List ℕ) : f p+H ≤ V*f p := by
    change f p+H ≤ (1+H)*f p
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by dsimp [f,stackFrameWords]; omega)) _
  induction d generalizing p s with
  | zero =>
    exact ⟨rfl,(by have := localT p; change c p+F≤L*c p; omega),
      (Nat.le_add_right (f p) H).trans (localS p)⟩
  | succ d ih =>
    by_cases hp : ok p=true
    · let w (i : ℕ) := work q ok c d (i::p)
      let v (i : ℕ) := peak q ok f d (i::p)
      let b := (Finset.range q).sup v
      let step := addChild (fun i a => run E n D G emit d (i::p) a)
      let select (i : ℕ) (a : MeteredSearch σ) :=
        if rowNormSq E n i=nextTarget G p then step i a else a
      let seed : MeteredSearch σ := ⟨s,c p+diagonalAccess p,0⟩
      let z := scanRow E step n 0 (nextTarget G p) seed
      have hr := scanRoot E n (nextTarget G p) step seed
      have hz : z.outputState = scan select q seed :=
        hr.1.trans ((row_eq_filtered ..).trans (rowScan_eq ..))
      have hrun : run E n D G emit (d+1) p s =
          ⟨z.outputState.outputState,z.ops+z.outputState.spent,f p+z.peak+z.outputState.high⟩ := by
        change (if ok p then _ else _) = _; rw [ite_eq_left hp]
      have hs (i : ℕ) (a : MeteredSearch σ) :
          (select i a).outputState = search q ok emit d (i::p) a.outputState := by
        by_cases e : rowNormSq E n i=nextTarget G p
        · simpa only [select,e,ite_true,step,addChild] using (ih (i::p) a.outputState).1
        · have hn : ok (i::p)=false := by
            cases h0 : ok (i::p) with
            | false => rfl
            | true => exact False.elim (e (accepted_rowNormSq h0))
          simp only [select,e,ite_false]
          cases d <;> simp [search,hn]
      have ht (i : ℕ) (_hi : i<q) (a : MeteredSearch σ) : (select i a).spent+F≤a.spent+L*w i :=
        by
        have zt : (run E n D G emit d (i::p) a.outputState).spent+F≤L*w i := (ih _ _).2.1
        by_cases e : rowNormSq E n i=nextTarget G p
        · simp only [select,e,ite_true,step,addChild]; omega
        · simp only [select,e,ite_false]; omega
      have hh (i : ℕ) (hi : i<q) (a : MeteredSearch σ) (ha : a.high≤V*b) :
        (select i a).high≤V*b := by
        by_cases e : rowNormSq E n i=nextTarget G p
        · simp only [select,e,ite_true,step,addChild]
          apply max_le _ ha
          exact (ih (i::p) a.outputState).2.2.trans (Nat.mul_le_mul_left V (Finset.le_sup (f:=v)
            (Finset.mem_range.mpr hi)))
        · simpa [select,e] using ha
      rw [hrun]
      refine ⟨?_,?_,?_⟩
      · change z.outputState.outputState = search q ok emit (d+1) p s
        rw [hz,search,ite_eq_left hp]
        exact scan_output select _ hs q seed
      · change z.ops+z.outputState.spent+F ≤ L*work q ok c (d+1) p
        rw [hz,work,ite_eq_left hp,scan_add,Nat.mul_add]
        have hsum : (scan select q seed).spent+q*F ≤
          c p+diagonalAccess p+L*∑ i∈Finset.range q,w i :=
          scan_spent select w L F q ht seed
        have hops : z.ops ≤ q*F := by
          simpa only [Nat.mul_comm F q] using (show z.ops≤F*q from hr.2.1)
        have hz0 := localT p
        change _ ≤ L*(∑ i∈Finset.range q,w i)+L*c p
        omega
      · change f p+z.peak+z.outputState.high ≤ V*peak q ok f (d+1) p
        rw [hz,peak,ite_eq_left hp,Nat.mul_add]
        have hsmall := scan_high select (V*b) q hh seed (Nat.zero_le _)
        have hstackFrame : z.peak≤H := hr.2.2
        have hloc := localS p
        change _ ≤ V*f p+V*b
        omega
    · have hf : ok p=false := Bool.eq_false_iff.mpr hp
      have hT := localT p
      have hS := localS p
      change (run E n D G emit (d+1) p s).outputState=search q ok emit (d+1) p s ∧
        (run E n D G emit (d+1) p s).spent+F≤L*work q ok c (d+1) p ∧
        (run E n D G emit (d+1) p s).high≤V*peak q ok f (d+1) p
      have hrun : run E n D G emit (d+1) p s=⟨s,c p,f p⟩ := by
        change (if ok p then _ else _) = _; rw [ite_eq_right hp]
      rw [hrun]
      simp only [search,work,peak,hf,Bool.false_eq_true,ite_false,Nat.add_zero]
      exact ⟨trivial,by omega,by omega⟩

/-- Run `run` from the empty prefix to depth `m`, decoding and passing each accepted realization
to `emit`. -/
@[expose] def rows {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) {σ : Type}
    (emit : ZMat m n → σ → σ) (s : σ) : MeteredSearch σ :=
  run E n D G (fun p a => emit (compositionMatrix E m n p) a) m [] s

theorem rows_output {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) {σ : Type}
    (emit : ZMat m n → σ → σ) (s : σ) :
    (rows E n D G emit s).outputState=search ((radix E)^n) (prefixTestPasses E n D G)
      (fun p a => emit (compositionMatrix E m n p) a) m [] s := (run_spec ..).1

theorem rows_work_le {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) {σ : Type}
    (emit : ZMat m n → σ → σ) (s : σ) :
    (rows E n D G emit s).spent≤workFactor n*work ((radix E)^n) (prefixTestPasses E n D G)
      (charge m n D) m [] :=
  (Nat.le_add_right _ _).trans (run_spec ..).2.1

theorem rows_peak_le {m : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m) {σ : Type}
    (emit : ZMat m n → σ → σ) (s : σ) :
    (rows E n D G emit s).high≤spaceFactor n*peak ((radix E)^n) (prefixTestPasses E n D G)
      (stackFrameWords m n D) m [] :=
  (run_spec ..).2.2

end HadamardCount.Listing.Search
