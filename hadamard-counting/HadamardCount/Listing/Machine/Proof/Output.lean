/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Tactic

/-!
# Output records of the listing machine

The full search reads the digits of each row in reverse stack order. The pivot search
reads the checked candidate in row order. Each writer ends one record and keeps the
caller’s stack.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions
open Code.Reg
open scoped BigOperators

private theorem finishWithWrites {x : Instance} {c c' : Config} {W k T S : ℕ} {cells : Finset ℕ}
    {post : Config → Prop} (h : Runs listingProgram x.input (2^W-1) cells c k c')
    (ht : k ≤ T) (hs : space x.input x.size c + cells.card * (W + 1) ≤ S)
    (hp : post c') : SegmentWithWrites x c ((W+1)^2*T) S W cells post := by
  have hb : bits ((2^W-1 : ℕ) : ℤ) ≤ W := by
    simp only [bits, Int.natAbs_natCast, Nat.size_le]
    have := Nat.two_pow_pos W
    omega
  have hs' := Nat.add_le_add_left (Nat.mul_le_mul_left cells.card (Nat.add_le_add_right hb 1))
    (space x.input x.size c)
  have hw := h.within (size := x.size) (hs'.trans hs)
  refine ⟨k, c', ⟨hw.reach, hw.defined, hw.time_le.trans ?_, hw.space_le⟩, h.agrees, hp⟩
  exact (Nat.mul_le_mul ht (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 2)).trans_eq
    (Nat.mul_comm _ _)

/-- A run fits any write region containing all of its allowed cells. -/
theorem Runs.enlarge {x : Instance} {V k : ℕ} {a b : Finset ℕ} {c c' : Config}
    (h : Runs listingProgram x.input V a c k c') (hab : a ⊆ b) :
    Runs listingProgram x.input V b c k c' := by
  induction h with
  | refl => exact .refl _
  | cons hf hw ha hs _ ih =>
    exact .cons hf hw (fun j hj => hab (ha j hj)) hs ih

/-- Continue a run in a larger write region and keep its initial run. -/
theorem wp_bind_run {x : Instance} {V : ℕ} {used cells : Finset ℕ} {c : Config}
    {Q R : ℕ → Config → Prop} (hsub : used ⊆ cells)
    (h : Wp listingProgram x.input V used c R)
    (next : ∀ k c', Runs listingProgram x.input V used c k c' → R k c' →
      Wp listingProgram x.input V cells c' fun j c'' => Q (k+j) c'') :
    Wp listingProgram x.input V cells c Q := by
  obtain ⟨k, c', hr, hR⟩ := h
  obtain ⟨j, c'', hr', hQ⟩ := next k c' hr hR
  exact ⟨k+j, c'', (hr.enlarge hsub).trans hr', hQ⟩

/-- A bound for the addresses in both record writers, including their jump targets. -/
@[expose] def writerAddressLimit (t n : ℕ) : ℕ :=
  1024 + 8*(t*t) + 8*(n*n) + 8*(t*n) + 8*t + 8*n

/-- The address bound fits a word at the search and leaf widths. -/
theorem writerAddressLimit_lt_pow {t n W : ℕ} (hW : 2*(t+n)+11 ≤ W) :
    writerAddressLimit t n < 2^W := by
  let U := 2^(2*(t+n))
  have hU : 1 ≤ U := Nat.one_le_pow _ _ (by decide)
  have ht : t ≤ 2^t := (Nat.lt_two_pow_self (n := t)).le
  have hn : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le
  have h (a b : ℕ) (ha : a ≤ 2^t ∨ a ≤ 2^n) (hb : b ≤ 2^t ∨ b ≤ 2^n) :
      a*b ≤ U := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      apply (Nat.mul_le_mul ha hb).trans <;> rw [← pow_add] <;>
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have htt := h t t (.inl ht) (.inl ht)
  have hnn := h n n (.inr hn) (.inr hn)
  have htn := h t n (.inl ht) (.inr hn)
  have htU : t ≤ U := by simpa using h t 1 (.inl ht) (.inl (Nat.one_le_pow _ _ (by decide)))
  have hnU : n ≤ U := by simpa using h n 1 (.inr hn) (.inl (Nat.one_le_pow _ _ (by decide)))
  calc
    writerAddressLimit t n < U * 2048 := by unfold writerAddressLimit; omega
    _ = 2^(2*(t+n)+11) := by rw [pow_add]; rfl
    _ ≤ 2^W := Nat.pow_le_pow_right (by decide) hW

private theorem entryLimit_lt_pow {x : Instance} {W : ℕ} (hW : x.b ≤ W) : x.E < 2^W := by
  have h := Nat.le_pow_clog (b := 2) (by decide) (2 + maxEntry x.G)
  have hE : x.E ≤ maxEntry x.G := radius_le_maxEntry x.D x.B x.G
  exact (show x.E < 2^x.b by change 2 + maxEntry x.G ≤ 2^x.b at h; omega).trans_le
    (Nat.pow_le_pow_right (by decide) hW)

/-- If the registers, plan, Gram copy and stack are fixed and the resulting output
buffer is empty, the search state is preserved. -/
theorem searchState_of_mem {x : Instance} {r : Route x} {p : List ℕ} {c c' : Config}
    (h : SearchState r p c) (hc : c'.current = [])
    (hlo : ∀ a < 39, c'.mem a = c.mem a) (h54 : c'.mem 54 = c.mem 54)
    (hhi : ∀ a ≥ 56, a ∉ Phase.leaf.cells x.t x.n →
      a ∉ Finset.Ico (pivotMatrixStart x.n) (pivotMatrixStart x.n+x.n*x.n) → c'.mem a = c.mem a)
    (hs : ∀ a ∈ Finset.Ico r.stack (r.stack + 2*(p.length*x.n)), c'.mem a = c.mem a) :
    SearchState r p c' := by
  rcases h with ⟨⟨⟨hn, he, hr⟩, ht, hst, hmd, hsb, hnsb⟩, -, hl, hcodes,
    hrc, hbase, hd, hrb, hre, hla, hpm, hm⟩
  have hlo' (a : ℕ) (ha : a < 39) : c'.mem a = c.mem a := hlo a ha
  have heq (a : ℕ) (ha : 56 ≤ a) (hb : a < 104) : c'.mem a = c.mem a :=
    hhi a ha (by simp [Phase.cells, Phase.registerBounds, Phase.arrays, candidateStart,
      eliminationStart]; omega) (by simp [pivotMatrixStart,pivotGramBase]; omega)
  have harr (a : ℕ) (ha : 128 ≤ a) (hb : a < candidateStart x.t x.n)
      (hq : a ∉ Finset.Ico (pivotMatrixStart x.n) (pivotMatrixStart x.n+x.n*x.n)) :
      c'.mem a = c.mem a := hhi a (by omega) (by
        simp only [Phase.cells, Phase.registerBounds, Phase.arrays, Finset.mem_union,
          Finset.mem_Ico]
        omega) hq
  have hrows := he.2.2.2.2.2.2.1
  have hcoeff := he.2.2.2.2.2.2.2.2.2.2.1
  have he' : EliminationState x c' := by
    simpa only [EliminationState, FirstSetupState,
      hlo' maximumEntry (by decide), hlo' maxDiagonal (by decide),
      hlo' Reg.nonnegative (by decide), hlo' entryLimit (by decide),
      heq gramBitCount (by decide) (by decide), heq coefficientBits (by decide) (by decide),
      heq positiveCap (by decide) (by decide), heq negativeCap (by decide) (by decide),
      heq gramCells (by decide) (by decide), heq pivotRowsBase (by decide) (by decide),
      heq firstTableBase (by decide) (by decide), heq secondTableBase (by decide) (by decide),
      heq termsBase (by decide) (by decide), heq coefficientsBase (by decide) (by decide),
      heq candidateBase (by decide) (by decide), heq fullStackBase (by decide) (by decide)] using he
  refine ⟨⟨⟨hn, he', ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, hc, hl, hcodes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases r with
    | full => trivial
    | pivot P =>
      rcases hr with ⟨hP, hplan, hgram⟩
      refine ⟨hP, ?_, ?_⟩
      · have hcert := Elimination.certifiedPlan_sound hP
        have hrt : P.r ≤ x.t := by simpa using Fintype.card_le_of_injective P.row hcert.2.2.1
        have hmul := Nat.mul_le_mul_left x.t hrt
        have e₁ := heq rank (by decide) (by decide)
        have e₂ := heq denominator (by decide) (by decide)
        have e₃ := heq pivotRowsBase (by decide) (by decide)
        have e₄ := heq coefficientsBase (by decide) (by decide)
        simp only [PlanCells.Holds, planCells, e₁, e₂, e₃, e₄] at hplan ⊢
        rcases hplan with ⟨h1,h2,h3,h4,h5,h6⟩
        refine ⟨h1,h2,h3,h4,?_,?_⟩
        · intro a
          have ha := a.isLt
          rw [hrows, Int.toNat_natCast] at h5 ⊢
          rw [harr _ (by unfold eliminationStart; omega) (by unfold candidateStart; omega)
            (by simp only [Finset.mem_Ico, pivotMatrixStart, pivotGramBase, eliminationStart]
                rw [Nat.mul_assoc 4]
                omega)]
          exact h5 a
        · intro i a
          have ha := rowIndex_lt i.isLt a.isLt
          have hcb : c.mem coefficientsBase =
              ((eliminationStart x.n + 2*x.t + 4*x.t*x.t : ℕ) : ℤ) := by
            push_cast
            exact hcoeff
          rw [hcb, Int.toNat_natCast] at h6 ⊢
          rw [harr _ (by unfold eliminationStart; omega) (by
            unfold candidateStart
            rw [Nat.mul_comm P.r i.val, Nat.mul_assoc 4, Nat.mul_assoc 5]
            omega) (by simp only [Finset.mem_Ico,pivotMatrixStart,pivotGramBase,eliminationStart]
                       rw [Nat.mul_assoc 4]
                       omega)]
          exact h6 i a
      · intro i j
        have hcert := Elimination.certifiedPlan_sound hP
        have hrn := hcert.2.1
        have hmul := Nat.mul_le_mul hrn hrn
        have ha := rowIndex_lt i.isLt j.isLt
        unfold HoldsPivotGram at hgram
        change c'.mem (pivotGramBase + P.r * i.val + j.val) = _
        rw [harr _ (by change 128 ≤ 128 + _ + _; omega) (by
          change 128 + _ + _ < _
          rw [Nat.mul_comm P.r i.val]
          unfold candidateStart eliminationStart
          rw [Nat.mul_assoc 4]
          omega) (by simp only [Finset.mem_Ico,pivotMatrixStart,pivotGramBase]
                     rw [Nat.mul_comm P.r i.val]
                     omega)]
        exact hgram i j
  all_goals try solve
    | rwa [hlo _ (by decide)]
    | cases r with
      | full => trivial
      | pivot _ => rwa [h54]
  intro i j hi
  have ha := rowIndex_lt hi (show x.n - 1 - j.val < x.n by have := j.isLt; omega)
  rw [hs _ (Finset.mem_Ico.mpr (by omega))]
  exact hm i j hi

/-- The instructions of the leaf check start at its entry label. -/
theorem leaf_placed : Placed listingProgram leafAt leafBlock := by
  have h : listingProgram = (firstSetupBlock ++ eliminationBlock ++ fullSetupBlock ++
      pivotSetupBlock ++ pivotCopyBlock ++ fullSearchBlock ++ pivotSearchBlock) ++ leafBlock := by
    simp only [listingProgram, List.append_assoc]
  have hlen : leafAt = (firstSetupBlock ++ eliminationBlock ++ fullSetupBlock ++
      pivotSetupBlock ++ pivotCopyBlock ++ fullSearchBlock ++ pivotSearchBlock).length := by
    rw [leafAt_eq]
    simp only [firstSetupBlock, eliminationBlock, fullSetupBlock, pivotSetupBlock,
      pivotCopyBlock, fullSearchBlock, pivotSearchBlock, List.length_append,
      elimination_code_length, Search.fullCode, Search.pivotCode]
    rfl
  rw [h, hlen]
  exact placed_append_left _ _

open Code.Leaf in
private theorem writeCandidate (x : Instance)
    (g : Fin (x.t*x.n) → ℤ) (hg : ∀ i, (g i).natAbs ≤ x.E)
    (V : ℕ) (hV : writerAddressLimit x.t x.n ≤ V) (hE : x.E ≤ V) :
    ∀ (m a : ℕ) (c : Config), a+m+1 = x.t*x.n → c.pc = outputEntry leafAt →
    c.mem leafOffset = a → c.mem leafCells = x.t*x.n →
    c.mem candidateBase = candidateStart x.t x.n →
    (∀ i : Fin (x.t*x.n), c.mem (candidateStart x.t x.n + i.val) = g i) →
    c.current = (List.ofFn g).take a →
    Wp listingProgram x.input V (Phase.leaf.cells x.t x.n) c fun k c' =>
      k = 4*(m+1) ∧ c'.pc = endRecord leafAt ∧ c'.current = List.ofFn g ∧
      c'.records = c.records := by
  have hV' : 1024 ≤ V := by unfold writerAddressLimit at hV; omega
  have hlabel : outputEntry leafAt ≤ 1024 := by rw [leafAt_eq]; decide
  have hcap : candidateStart x.t x.n + x.t*x.n ≤ V := by
    unfold writerAddressLimit at hV
    unfold candidateStart eliminationStart
    rw [Nat.mul_assoc 5, Nat.mul_assoc 4]
    omega
  have castLimit : (candidateStart x.t x.n : ℤ) + (x.t*x.n : ℕ) ≤ V := by
    exact_mod_cast hcap
  have hlenV : (x.t : ℤ) * x.n ≤ V := by
    exact_mod_cast (show x.t*x.n ≤ V by omega)
  intro m
  induction m with
  | zero =>
    intro a c ha hpc hoff hlen hbase hdata hcur
    let i : Fin (x.t*x.n) := ⟨a, by omega⟩
    have hcell : c.mem (candidateStart x.t x.n+a) = g i := hdata i
    have hv := hg i
    have ha' : a + 1 = x.t*x.n := by omega
    have hc : a < (List.ofFn g).length := by simp; omega
    have hadd : (List.ofFn g).take a ++ [g i] = List.ofFn g := by
      rw [← List.getElem_ofFn (h := hc), ← List.take_succ_eq_append_getElem hc, ha']
      simp
    cases c with
    | mk pc mem written records current =>
      dsimp only at hpc hoff hlen hbase hdata hcur hcell
      subst pc current
      refine Wp.load (a := candidateStart x.t x.n+a) (leaf_placed.fetch (i := 84) rfl)
        (by norm [leafX, leafOffset, leafCells, candidateBase, hbase, hoff, Nat.cast_add]; omega)
        (by fits [leafX, leafOffset, leafCells, candidateBase, hbase, hoff, hcell, Nat.cast_add])
        (by fits [leafX, leafOffset, leafCells, candidateBase,
          Phase.cells, Phase.registerBounds]) ?_
      norm [leafX, leafOffset, leafCells, candidateBase, hcell]
      ram_step (fetch := leaf_placed.fetch (i := 85) rfl)
        [leafX, leafOffset, leafCells, candidateBase,
          Phase.cells, Phase.registerBounds, hcell]
      refine Wp.compute (leaf_placed.fetch (i := 86) rfl)
        rfl (by fits [leafX, leafOffset, leafCells, candidateBase, hoff])
        (by fits [leafX, leafOffset, leafCells, candidateBase,
          Phase.cells, Phase.registerBounds]) ?_
      norm [leafX, leafOffset, leafCells, candidateBase, hoff]
      refine Wp.jumpIf_neg (leaf_placed.fetch (i := 87) rfl)
        (by cond [leafX, leafOffset, leafCells, candidateBase, hlen])
        (by fits [leafX, leafOffset, leafCells, candidateBase, hlen]) ?_
      exact Wp.done ⟨rfl, rfl, hadd, rfl⟩
  | succ m ih =>
    intro a c ha hpc hoff hlen hbase hdata hcur
    let i : Fin (x.t*x.n) := ⟨a, by omega⟩
    have hcell : c.mem (candidateStart x.t x.n+a) = g i := hdata i
    have hv := hg i
    have hc : a < (List.ofFn g).length := by simp; omega
    have hadd : (List.ofFn g).take a ++ [g i] = (List.ofFn g).take (a+1) := by
      rw [List.take_succ_eq_append_getElem hc]
      simp [i]
    cases c with
    | mk pc mem written records current =>
      dsimp only at hpc hoff hlen hbase hdata hcur hcell
      subst pc current
      refine Wp.load (a := candidateStart x.t x.n+a) (leaf_placed.fetch (i := 84) rfl)
        (by norm [leafX, leafOffset, leafCells, candidateBase, hbase, hoff, Nat.cast_add]; omega)
        (by fits [leafX, leafOffset, leafCells, candidateBase, hbase, hoff, hcell, Nat.cast_add])
        (by fits [leafX, leafOffset, leafCells, candidateBase,
          Phase.cells, Phase.registerBounds]) ?_
      norm [leafX, leafOffset, leafCells, candidateBase, hcell]
      ram_step (fetch := leaf_placed.fetch (i := 85) rfl)
        [leafX, leafOffset, leafCells, candidateBase,
          Phase.cells, Phase.registerBounds, hcell]
      refine Wp.compute (leaf_placed.fetch (i := 86) rfl)
        rfl (by fits [leafX, leafOffset, leafCells, candidateBase, hoff])
        (by fits [leafX, leafOffset, leafCells, candidateBase,
          Phase.cells, Phase.registerBounds]) ?_
      norm [leafX, leafOffset, leafCells, candidateBase, hoff]
      refine Wp.jumpIf_pos (leaf_placed.fetch (i := 87) rfl)
        (by cond [leafX, leafOffset, leafCells, candidateBase, hlen])
        (by fits [leafX, leafOffset, leafCells, candidateBase, hlen]) ?_
      refine Wp.mono (ih (a+1) _ (by omega) rfl
        (by norm [leafX, leafOffset, leafCells, candidateBase, hoff, Nat.cast_add]; omega)
        (by norm [leafX, leafOffset, leafCells, candidateBase, hlen])
        (by norm [leafX, leafOffset, leafCells, candidateBase, hbase]) ?_ hadd) ?_
      · intro j
        have hn : 132 ≤ candidateStart x.t x.n + j.val := by
          unfold candidateStart eliminationStart; omega
        norm [leafX, leafOffset, leafCells, candidateBase, hdata]
      · rintro k c' ⟨hk, hp, hcur', hr⟩
        exact ⟨by omega, hp, hcur', hr⟩

private theorem rowMajor_ofFn {t n : ℕ} (A : ZMat t n) :
    rowMajor A = List.ofFn
      (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  rw [List.ofFn_mul]
  simp only [rowMajor, List.flatMap_def, List.finRange, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he : (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
    change j.val + n * i.val = _
    ac_rfl
  simp only [← he, Fin.eta, Equiv.symm_apply_apply]

private theorem candidate_mem_flat {x : Instance} {A : ZMat x.t x.n} {c : Config}
    (h : HoldsCandidate A c) (k : Fin (x.t*x.n)) :
    c.mem (candidateStart x.t x.n+k.val) =
      A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [Equiv.symm_apply_apply]
  change c.mem (candidateStart x.t x.n + (j.val + x.n*i.val)) = _
  rw [show candidateStart x.t x.n + (j.val + x.n*i.val) =
    candidateStart x.t x.n + i.val*x.n + j.val by ring]
  exact h i j

open Code.Leaf in
private theorem candidateWriter (x : Instance) (A : ZMat x.t x.n)
    (V : ℕ) (hV : writerAddressLimit x.t x.n ≤ V) (hE : x.E ≤ V)
    (hA : ∀ i j, (A i j).natAbs ≤ x.E)
    (c : Config) (hpc : c.pc = startOutput leafAt)
    (hlen : c.mem leafCells = x.t*x.n) (hbase : c.mem candidateBase = candidateStart x.t x.n)
    (hdata : HoldsCandidate A c) (hcur : c.current = []) :
    Wp listingProgram x.input V (Phase.leaf.cells x.t x.n) c fun k c' =>
      k = 4 + 4*(x.t*x.n) ∧
      c'.pc = Search.returnToParent (pivotSearchAt + Search.pivotStart.length) ∧
      c'.current = [] ∧ c'.records = c.records ++ [rowMajor A] := by
  have hV' : 1024 ≤ V := by unfold writerAddressLimit at hV; omega
  have hlabel : endRecord leafAt ≤ 1024 := by rw [leafAt_eq]; decide
  have hreturn :
      Search.returnToParent (pivotSearchAt + Search.pivotStart.length) ≤ 1024 := by
    rw [pivotSearchAt_eq]; decide
  have hlenV : (x.t : ℤ)*x.n ≤ V := by
    exact_mod_cast (show x.t*x.n ≤ V by unfold writerAddressLimit at hV; omega)
  let g : Fin (x.t*x.n) → ℤ := fun k =>
    A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hg (i : Fin (x.t*x.n)) : (g i).natAbs ≤ x.E := hA _ _
  have hflat (k : Fin (x.t*x.n)) :
      c.mem (candidateStart x.t x.n+k.val) = g k := candidate_mem_flat hdata k
  have hrow : rowMajor A = List.ofFn g := rowMajor_ofFn A
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hlen hbase hflat hcur
    subst pc current
    refine Wp.assign (leaf_placed.fetch (i := 82) rfl) (by fits)
      (by fits [leafX, leafOffset, leafCells, candidateBase,
        Phase.cells, Phase.registerBounds]) ?_
    norm
    by_cases hz : x.t*x.n = 0
    · have hzero : (x.t : ℤ)*x.n = 0 := by exact_mod_cast hz
      refine Wp.jumpIf_pos (leaf_placed.fetch (i := 83) rfl)
        (by cond [leafX, leafOffset, leafCells, candidateBase, hlen, hzero])
        (by fits [leafX, leafOffset, leafCells, candidateBase, hlen]) ?_
      refine Wp.endRecord (leaf_placed.fetch (i := 88) rfl) ?_
      refine Wp.jump (leaf_placed.fetch (i := 89) rfl)
        (by omega) ?_
      have hnil : List.ofFn g = [] := List.length_eq_zero_iff.mp (by simp [hz])
      exact Wp.done ⟨by omega, rfl, rfl, by rw [hrow, hnil]⟩
    · have hnz : (x.t : ℤ)*x.n ≠ 0 := by exact_mod_cast hz
      refine Wp.jumpIf_neg (leaf_placed.fetch (i := 83) rfl)
        (by cond [leafX, leafOffset, leafCells, candidateBase, hlen, hnz])
        (by fits [leafX, leafOffset, leafCells, candidateBase, hlen]) ?_
      refine Wp.bind (writeCandidate x g hg V hV hE (x.t*x.n-1) 0 _
        (by omega) rfl
        rfl (by norm [leafX, leafOffset, leafCells, candidateBase, hlen])
        (by norm [leafX, leafOffset, leafCells, candidateBase, hbase]) ?_ (by simp)) ?_
      · intro i
        have ha : 132 ≤ candidateStart x.t x.n+i.val := by
          unfold candidateStart eliminationStart; omega
        norm [leafX, leafOffset, leafCells, candidateBase, hflat]
      · rintro k c' ⟨hk,hpc',hc',hr'⟩
        cases c' with
        | mk pc' mem' written' records' current' =>
          dsimp only at hpc' hc' hr'
          subst pc' records' current'
          refine Wp.endRecord (leaf_placed.fetch (i := 88) rfl) ?_
          refine Wp.jump (leaf_placed.fetch (i := 89) rfl)
            (by omega) ?_
          exact Wp.done ⟨by omega, rfl, rfl, by rw [hrow]⟩

private theorem pivotOutputContract :
    ∀ (x : Instance) (P : Plan x.t) p c (A : ZMat x.t x.n),
      let r := Route.pivot P
      let W := Leaf.leafWordBits x.t x.n x.b x.bc
      c.pc = Code.Leaf.startOutput leafAt → SearchState r p c → HoldsCandidate A c →
      c.mem Reg.leafCells = x.t*x.n → (∀ i j, (A i j).natAbs ≤ x.E) →
      SegmentWithWrites x c ((W+1)^2 * Leaf.accessOps x.t x.n * Leaf.outputOps x.t x.n P.r)
        (space x.input x.size c + (Phase.leaf.cells x.t x.n).card * (W+1))
        W (Phase.leaf.cells x.t x.n) fun c' =>
          c'.pc = Search.returnToParent r.bodyAt ∧ SearchState r p c' ∧
          KeepsPrefix r p c c' ∧ c'.records = c.records ++ [rowMajor A] := by
  intro x P p c A r W hpc hf hdata hlen hA
  let V := 2^W-1
  have hV : writerAddressLimit x.t x.n ≤ V :=
    Nat.le_sub_one_of_lt (writerAddressLimit_lt_pow (by dsimp [W, Leaf.leafWordBits]; omega))
  have hE : x.E ≤ V :=
    Nat.le_sub_one_of_lt (entryLimit_lt_pow (by dsimp [W, Leaf.leafWordBits]; omega))
  have hbase : c.mem candidateBase = candidateStart x.t x.n :=
    hf.1.1.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨k,c',hr,hk,hpc',hc',hrec⟩ :=
    candidateWriter x A V hV hE hA c hpc hlen hbase hdata hf.2.1
  let Q := compositionMatrix r.E P.r x.n p
  have hentries : 4*(x.t*x.n) ≤ ∑ i : Fin x.t, ∑ j : Fin x.n,
      ((Leaf.cell P Q i j).ops 0+4) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
        Nat.le_add_left 4 ((Leaf.cell P Q i j).ops 0)))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hstart : 4 ≤ Leaf.outputOps x.t x.n P.r := by unfold Leaf.outputOps; omega
  have hentries' := hentries.trans (Leaf.materialize_ops_le P Q)
  have cap : k ≤ 2 * Leaf.outputOps x.t x.n P.r := by omega
  have hw : 2 ≤ Leaf.accessOps x.t x.n := by unfold Leaf.accessOps; omega
  have ht := cap.trans (Nat.mul_le_mul_right _ hw)
  have keep (a : ℕ) (ha : a ∈ Finset.Ico r.stack (r.stack+2*(p.length*x.n))) :
      c'.mem a = c.mem a := by
    apply hr.mem_eq_of_notMem
    have hcert := Elimination.certifiedPlan_sound hf.1.1.2.2.1
    have hn := Nat.mul_le_mul_right x.n (hf.2.2.1.trans hcert.2.1)
    simp only [Finset.mem_Ico, r, Route.stack] at ha
    simp only [Phase.cells, Phase.registerBounds, Phase.arrays, Finset.mem_union, Finset.mem_Ico]
    unfold pivotStackStart at ha
    unfold candidateStart eliminationStart
    rw [Nat.mul_assoc 2] at ha
    rw [Nat.mul_assoc 4]
    omega
  rw [Nat.mul_assoc]
  apply finishWithWrites hr ht le_rfl
  refine ⟨hpc', searchState_of_mem hf hc' ?_ ?_ ?_ keep, keep, hrec⟩
  · intro a ha
    apply hr.mem_eq_of_notMem
    simp [Phase.cells, Phase.registerBounds, Phase.arrays, candidateStart, eliminationStart]
    omega
  · apply hr.mem_eq_of_notMem
    simp [Phase.cells, Phase.registerBounds, Phase.arrays, candidateStart, eliminationStart]
    omega
  · exact fun _ _ ha _ => hr.mem_eq_of_notMem ha


private abbrev fullBody := fullSearchAt + Search.fullStart.length
private abbrev fullLeaf := Search.visitLeaf fullBody

private def stackLetter (B n i j : ℕ) : ℕ := B + 2*(i*n+(n-1-j))+1

private def fullOutputCells : Finset ℕ := Finset.Ico 39 41 ∪ Finset.Ico 51 54

private theorem full_fetch {k : ℕ} {ins : Instruction}
    (h : fullSearchBlock[80 + k]? = some ins) :
    listingProgram[fullLeaf + k]? = some ins := by
  dsimp only [fullLeaf, fullBody, Search.visitLeaf, Search.fullStart, List.length]
  repeat rw [Nat.add_assoc fullSearchAt]
  exact fullSearch_placed.fetch h

local macro "full_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ram_step (fetch := by
      dsimp only [Search.FullOutput.writeRow, Search.FullOutput.writeEntry,
        Search.FullOutput.endRecord]
      repeat rw [Nat.add_assoc fullLeaf]
      apply full_fetch; rfl)
    [fullOutputCells, outputRowBase, outputRowEnd, firstAddress, outputRow,
      trial, rowCells, stackBase, searchRows, $ts,*])

/-- The record prefix gains the entry at the current row-major index. -/
private theorem takeRowMajor_succ {t n : ℕ} (A : ZMat t n) (i : Fin t) (j : Fin n) :
    (rowMajor A).take (i.val*n+j.val) ++ [A i j] =
      (rowMajor A).take (i.val*n+j.val+1) := by
  rw [rowMajor_ofFn]
  have hk := rowIndex_lt i.isLt j.isLt
  have hk' : i.val*n+j.val < (List.ofFn
      (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).length := by
    simpa only [List.length_ofFn] using hk
  rw [List.take_succ_eq_append_getElem hk', List.getElem_ofFn]
  have he : (⟨i.val*n+j.val,hk⟩ : Fin (t*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    ring
  simp [he]

open Search.FullOutput in
private theorem writeFullRow (x : Instance) (A : ZMat x.t x.n)
    (V B : ℕ) (hB : 56 ≤ B) (hV : 1024 ≤ V) (hcap : B+2*(x.t*x.n) ≤ V)
    (hA : ∀ i j, (A i j).natAbs ≤ V) (i : Fin x.t) :
    ∀ (m j : ℕ) (c : Config), j+m+1 = x.n → c.pc = writeEntry fullLeaf →
    c.mem outputRowBase = (B : ℤ)+2*(i.val*x.n : ℕ) →
    c.mem firstAddress = stackLetter B x.n i.val j →
    (∀ q : Fin x.n, c.mem (stackLetter B x.n i.val q.val) = A i q) →
    c.current = (rowMajor A).take (i.val*x.n+j) →
    Wp listingProgram x.input V (Finset.Ico 39 41) c fun k c' =>
      k = 4*(m+1) ∧ c'.pc = fullLeaf+10 ∧
      c'.current = (rowMajor A).take ((i.val+1)*x.n) ∧ c'.records = c.records := by
  have hlab : writeEntry (Search.visitLeaf (fullSearchAt + Search.fullStart.length)) = 404 := by
    rw [fullSearchAt_eq]; decide
  intro m
  induction m with
  | zero =>
    intro j c hj hpc hb hf hd hc
    let q : Fin x.n := ⟨j, by omega⟩
    have hq : c.mem (stackLetter B x.n i.val j) = A i q := hd q
    have hv := hA i q
    have hi := Nat.mul_le_mul_right x.n i.isLt
    rw [Nat.succ_mul] at hi
    have he : i.val*x.n+j+1 = (i.val+1)*x.n := by rw [Nat.succ_mul]; omega
    have hs : stackLetter B x.n i.val j = B+2*(i.val*x.n)+1 := by
      unfold stackLetter
      omega
    have haddr : stackLetter B x.n i.val j ≤ V := by unfold stackLetter; omega
    have hpos : 56 ≤ stackLetter B x.n i.val j := by unfold stackLetter; omega
    have hout := takeRowMajor_succ A i q
    change _ ++ [A i q] = (rowMajor A).take (i.val*x.n+j+1) at hout
    rw [he] at hout
    cases c with
    | mk pc mem written records current =>
      dsimp only at hpc hb hf hd hc hq
      subst pc current
      refine Wp.load (a := stackLetter B x.n i.val j) (full_fetch (k := 6) rfl)
        (by simp [offset, hf]) (by fits [trial, firstAddress, hf, hq])
        (by decide) ?_
      norm [hq]
      full_step []
      full_step [hf]
      refine Wp.jumpIf_neg (full_fetch (k := 9) rfl)
        (by cond [outputRowBase, hb, hs, Nat.cast_add, Nat.cast_mul])
        (by fits [outputRowBase, hb, hlab]) ?_
      exact Wp.done ⟨rfl, rfl, hout, rfl⟩
  | succ m ih =>
    intro j c hj hpc hb hf hd hc
    let q : Fin x.n := ⟨j, by omega⟩
    have hq : c.mem (stackLetter B x.n i.val j) = A i q := hd q
    have hv := hA i q
    have hi := Nat.mul_le_mul_right x.n i.isLt
    rw [Nat.succ_mul] at hi
    have hs : stackLetter B x.n i.val j < B+2*(x.t*x.n) := by
      unfold stackLetter
      omega
    have hs' : ((stackLetter B x.n i.val j : ℕ) : ℤ)-2 = stackLetter B x.n i.val (j+1) := by
      unfold stackLetter
      omega
    have hgt : (B : ℤ)+2*(i.val*x.n : ℕ) < (stackLetter B x.n i.val j : ℕ)-2 := by
      unfold stackLetter
      omega
    have haddr : stackLetter B x.n i.val j ≤ V := by unfold stackLetter; omega
    have hpos : 56 ≤ stackLetter B x.n i.val j := by unfold stackLetter; omega
    have hout := takeRowMajor_succ A i q
    change _ ++ [A i q] = (rowMajor A).take (i.val*x.n+j+1) at hout
    cases c with
    | mk pc mem written records current =>
      dsimp only at hpc hb hf hd hc hq
      subst pc current
      refine Wp.load (a := stackLetter B x.n i.val j) (full_fetch (k := 6) rfl)
        (by simp [offset, hf]) (by fits [trial, firstAddress, hf, hq])
        (by decide) ?_
      norm [hq]
      full_step []
      full_step [hf]
      refine Wp.jumpIf_pos (full_fetch (k := 9) rfl)
        (by cond [outputRowBase, hb]) (by fits [outputRowBase, hb, hlab]) ?_
      refine Wp.mono (ih (j+1) _ (by omega) rfl (by norm [outputRowBase, firstAddress, trial, hb])
        (by norm [firstAddress, hs']) ?_ (by simpa only [Nat.add_assoc] using hout)) ?_
      · intro q'
        have hq' : 56 ≤ stackLetter B x.n i.val q'.val := by unfold stackLetter; omega
        norm [trial, firstAddress, hd]
      · rintro k c' ⟨hk,hpc',hcur,hrec⟩
        exact ⟨by omega, hpc', hcur, hrec⟩

open Search.FullOutput in
private theorem writeFullRows (x : Instance) (A : ZMat x.t x.n)
    (V B : ℕ) (hB : 56 ≤ B) (hV : 1024 ≤ V) (hcap : B+2*(x.t*x.n) ≤ V)
    (hA : ∀ i j, (A i j).natAbs ≤ V) (hn : 0 < x.n)
    (htV : x.t ≤ V) (hnV : 2*x.n ≤ V) :
    ∀ (m i : ℕ) (c : Config), i+m+1 = x.t → c.pc = writeRow fullLeaf →
    c.mem outputRowBase = (B : ℤ)+2*(i*x.n : ℕ) →
    c.mem outputRow = i → c.mem rowCells = 2*x.n → c.mem searchRows = x.t →
    (∀ (i : Fin x.t) (j : Fin x.n), c.mem (stackLetter B x.n i.val j.val) = A i j) →
    c.current = (rowMajor A).take (i*x.n) →
    Wp listingProgram x.input V fullOutputCells c fun k c' =>
      k = (m+1)*(5+4*x.n) ∧ c'.pc = endRecord fullLeaf ∧
      c'.current = rowMajor A ∧ c'.records = c.records := by
  have hlabel : writeRow (Search.visitLeaf (fullSearchAt + Search.fullStart.length)) = 402 := by
    rw [fullSearchAt_eq]; decide
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i c hi hpc hb ho hn2 ht hd hc
    let ii : Fin x.t := ⟨i, by omega⟩
    have himul := Nat.mul_le_mul_right x.n ii.isLt
    change (i+1)*x.n ≤ x.t*x.n at himul
    rw [Nat.succ_mul] at himul
    have hmul (q : ℕ) : (q+1)*x.n = q*x.n+x.n := Nat.succ_mul q x.n
    have hzero : (stackLetter B x.n i 0 : ℤ) =
        (B : ℤ)+2*(i*x.n : ℕ)+2*x.n-1 := by unfold stackLetter; omega
    have hva : (B : ℤ)+2*(i*x.n : ℕ)+2*x.n ≤ V := by omega
    have sub : Finset.Ico 39 41 ⊆ fullOutputCells := Finset.subset_union_left
    cases c with
    | mk pc mem written records current =>
      dsimp only at hpc hb ho hn2 ht hd hc
      subst pc
      full_step [hb, hn2]
      full_step []
      refine wp_bind_run sub (writeFullRow x A V B hB hV hcap hA ii
        (x.n-1) 0 _ (by omega) rfl
        (by norm [outputRowBase, outputRowEnd, firstAddress, hb]; rfl)
        ?_ ?_ (by simpa using hc)) ?_
      · norm [firstAddress, hb, hn2]
        exact hzero.symm
      · intro q
        have hq : 56 ≤ stackLetter B x.n i q.val := by unfold stackLetter; omega
        dsimp only [ii]
        norm [firstAddress, outputRowEnd]
        exact hd ii q
      · rintro k c' hr ⟨hk,hpc',hc',hrec⟩
        have hend : c'.mem outputRowEnd = (B : ℤ)+2*(i*x.n : ℕ)+2*x.n := by
          rw [hr.mem_eq_of_notMem (a := outputRowEnd) (by decide)]
          norm [outputRowEnd, firstAddress, hb, hn2]
        have hori : c'.mem outputRow = i := by
          rw [hr.mem_eq_of_notMem (a := outputRow) (by decide)]
          norm [outputRow, outputRowEnd, firstAddress, ho]
        have hrow : c'.mem rowCells = 2*x.n := by
          rw [hr.mem_eq_of_notMem (a := rowCells) (by decide)]
          norm [rowCells, outputRowEnd, firstAddress, hn2]
        have hsrow : c'.mem searchRows = x.t := by
          rw [hr.mem_eq_of_notMem (a := searchRows) (by decide)]
          norm [searchRows, outputRowEnd, firstAddress, ht]
        have hdata (a : Fin x.t) (b : Fin x.n) :
            c'.mem (stackLetter B x.n a.val b.val) = A a b := by
          have hp : 56 ≤ stackLetter B x.n a.val b.val := by unfold stackLetter; omega
          rw [hr.mem_eq_of_notMem (a := stackLetter B x.n a.val b.val)
            (by simp only [Finset.mem_Ico]; omega)]
          norm [outputRowEnd, firstAddress, hd]
        cases c' with
        | mk pc' mem' written' records' cur' =>
          dsimp only at hpc' hc' hrec hend hori hrow hsrow hdata
          subst pc' records' cur'
          full_step [hend]
          full_step [hori]
          by_cases hm : m = 0
          · refine Wp.jumpIf_neg (full_fetch (k := 12) rfl)
              (by cond [outputRow, searchRows, hsrow])
              (by fits [outputRow, searchRows, hsrow, hlabel]) ?_
            apply Wp.done
            refine ⟨by subst m; omega, rfl, ?_, rfl⟩
            change (rowMajor A).take ((i+1)*x.n) = _
            rw [show i+1 = x.t by omega]
            rw [rowMajor_ofFn]
            simp
          · refine Wp.jumpIf_pos (full_fetch (k := 12) rfl)
              (by cond [outputRow, searchRows, hsrow])
              (by fits [outputRow, searchRows, hsrow, hlabel]) ?_
            refine Wp.mono (ih (m-1) (by omega) (i+1) _ (by omega) rfl ?_
              (by norm [outputRow, Nat.cast_add]; omega)
              (by norm [outputRow, outputRowBase, rowCells, hrow])
              (by norm [outputRow, outputRowBase, searchRows, hsrow]) ?_ rfl) ?_
            · norm [outputRow, outputRowBase, hend, hmul, Nat.cast_add, Nat.cast_mul]
              omega
            · intro a b
              have hp : 56 ≤ stackLetter B x.n a.val b.val := by unfold stackLetter; omega
              norm [outputRow, outputRowBase, hdata]
            · rintro k' c'' ⟨h1,h2,h3,h4⟩
              refine ⟨?_,h2,h3,h4⟩
              rw [show m-1+1 = m by omega] at h1
              rw [Nat.succ_mul]
              omega

open Search.FullOutput in
private theorem fullWriter (x : Instance) (A : ZMat x.t x.n)
    (V : ℕ) (hV : writerAddressLimit x.t x.n ≤ V)
    (hA : ∀ i j, (A i j).natAbs ≤ V)
    (c : Config) (hpc : c.pc = fullLeaf)
    (hb : c.mem stackBase = fullStackStart x.t x.n+2)
    (hrows : c.mem searchRows = x.t) (hn2 : c.mem rowCells = 2*x.n)
    (hd : ∀ (i : Fin x.t) (j : Fin x.n),
      c.mem (stackLetter (fullStackStart x.t x.n+2) x.n i.val j.val) = A i j)
    (hc : c.current = []) :
    Wp listingProgram x.input V fullOutputCells c fun k c' =>
      k ≤ outputWork x.t x.t x.n ∧ c'.pc = Search.returnToParent fullBody ∧
      c'.current = [] ∧ c'.records = c.records ++ [rowMajor A] := by
  let B := fullStackStart x.t x.n+2
  have hB : 56 ≤ B := by unfold B fullStackStart candidateStart eliminationStart; omega
  have hV' : 1024 ≤ V := by unfold writerAddressLimit at hV; omega
  have ht : x.t ≤ V := by unfold writerAddressLimit at hV; omega
  have hn : 2*x.n ≤ V := by unfold writerAddressLimit at hV; omega
  have hcap : B+2*(x.t*x.n) ≤ V := by
    unfold B fullStackStart candidateStart eliminationStart
    rw [Nat.mul_assoc 4, Nat.mul_assoc 5]
    unfold writerAddressLimit at hV
    omega
  have hlabel : endRecord (Search.visitLeaf (fullSearchAt+Search.fullStart.length)) = 411 := by
    rw [fullSearchAt_eq]; decide
  have hret : Search.returnToParent fullBody = 391 := by
    simp only [fullBody, Search.returnToParent, fullSearchAt_eq]; decide
  have hwork : 4+x.t*(5+4*x.n) + 2 ≤ outputWork x.t x.t x.n ∨ x.t*x.n = 0 := by
    rcases Nat.eq_zero_or_pos x.t with h | h
    · exact Or.inr (by simp [h])
    rcases Nat.eq_zero_or_pos x.n with hn | hn
    · exact Or.inr (by simp [hn])
    left
    unfold outputWork
    have hcoord : 3 ≤ coordWork x.t x.n := by unfold coordWork; omega
    have hx : 3 ≤ x.n*coordWork x.t x.n :=
      hcoord.trans (Nat.le_mul_of_pos_left _ hn)
    calc 4+x.t*(5+4*x.n)+2 ≤ 4+x.t*(5+4*x.n+2) := by
          simp only [Nat.mul_add]
          have h2 := Nat.le_mul_of_pos_left 2 h
          omega
         _ ≤ _ := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_left
          rw [Nat.mul_add, Nat.mul_comm x.n 4]
          omega
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hb hrows hn2 hd hc
    subst pc current
    change mem stackBase = (B : ℕ) at hb
    ram_step (fetch := Nat.add_zero fullLeaf ▸ full_fetch (k := 0) rfl)
      [fullOutputCells, outputRowBase, outputRowEnd, firstAddress, outputRow,
        trial, rowCells, stackBase, searchRows, hb]
    by_cases htz : x.t = 0
    · refine Wp.jumpIf_pos (full_fetch (k := 1) rfl)
        (by cond [searchRows, hrows, htz])
        (by fits [searchRows, hrows, hlabel]) ?_
      refine Wp.endRecord (full_fetch (k := 13) rfl) ?_
      refine Wp.jump (full_fetch (k := 14) rfl) (by rw [hret]; omega) ?_
      apply Wp.done
      refine ⟨by simp [outputWork, htz], rfl, rfl, ?_⟩
      have hh : rowMajor A = [] := List.length_eq_zero_iff.mp (by rw [rowMajor_ofFn]; simp [htz])
      rw [hh]
    · refine Wp.jumpIf_neg (full_fetch (k := 1) rfl)
        (by cond [searchRows, hrows])
        (by fits [searchRows, hrows, hlabel]) ?_
      by_cases hnz : x.n = 0
      · refine Wp.jumpIf_pos (full_fetch (k := 2) rfl)
          (by cond [rowCells, hn2, hnz])
          (by fits [rowCells, hn2, hlabel]) ?_
        refine Wp.endRecord (full_fetch (k := 13) rfl) ?_
        refine Wp.jump (full_fetch (k := 14) rfl) (by rw [hret]; omega) ?_
        apply Wp.done
        refine ⟨by simp [outputWork, hnz]; omega, rfl, rfl, ?_⟩
        have hh : rowMajor A = [] := List.length_eq_zero_iff.mp (by rw [rowMajor_ofFn]; simp [hnz])
        rw [hh]
      · refine Wp.jumpIf_neg (full_fetch (k := 2) rfl)
          (by cond [rowCells, hn2])
          (by fits [rowCells, hn2, hlabel]) ?_
        full_step []
        refine Wp.bind (writeFullRows x A V B hB hV' hcap hA (by omega) ht hn
          (x.t-1) 0 _ (by omega) rfl
          (by norm [outputRow, outputRowBase, hb, Nat.zero_mul, Int.natCast_zero, mul_zero]) rfl
          (by norm [outputRow, outputRowBase, rowCells, hn2])
          (by norm [outputRow, outputRowBase, searchRows, hrows]) ?_ (by simp)) ?_
        · intro i j
          have haddr : 56 ≤ stackLetter B x.n i.val j.val := by unfold stackLetter; omega
          norm [outputRow, outputRowBase]
          exact hd i j
        · rintro k c' ⟨hk,hpc',hcur,hrec⟩
          cases c' with
          | mk pc' mem' written' records' current' =>
            dsimp only at hpc' hcur hrec
            subst pc' records' current'
            refine Wp.endRecord (full_fetch (k := 13) rfl) ?_
            refine Wp.jump (full_fetch (k := 14) rfl) (by rw [hret]; omega) ?_
            apply Wp.done
            refine ⟨?_, rfl, rfl, rfl⟩
            rw [show x.t-1+1 = x.t by omega] at hk
            have h := hwork.resolve_right (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))
            omega

private theorem fullOutputContract :
    ∀ (x : Instance) p c,
      let r := Route.full (x := x)
      c.pc = Search.visitLeaf r.bodyAt → SearchState r p c → p.length = x.t →
      SegmentWithWrites x c ((r.W+1)^2 * outputWork p.length x.t x.n)
        (space x.input x.size c + 25*(r.W+1)) r.W fullOutputCells fun c' =>
          c'.pc = Search.returnToParent r.bodyAt ∧ SearchState r p c' ∧ KeepsPrefix r p c c' ∧
          c'.records = c.records ++ [rowMajor (compositionMatrix r.E x.t x.n p)] := by
  intro x p c r hpc hf hp
  let V := 2^r.W-1
  let A := compositionMatrix r.E x.t x.n p
  have hV : writerAddressLimit x.t x.n ≤ V := by
    exact Nat.le_sub_one_of_lt (writerAddressLimit_lt_pow (by
      change 2*(x.t+x.n)+11 ≤ wordBits x.t x.n x.b
      unfold wordBits coreWidth
      rw [Nat.add_mul]
      omega))
  have hE : r.E ≤ V := by
    have h : r.E ≤ x.E :=
      (clippedBound_le_clip x.D (some x.E) x.G).trans (min_le_right _ _)
    apply h.trans
    exact Nat.le_sub_one_of_lt (entryLimit_lt_pow (by
      change x.b ≤ wordBits x.t x.n x.b
      unfold wordBits coreWidth
      omega))
  have hA (i : Fin x.t) (j : Fin x.n) : (A i j).natAbs ≤ V := by
    dsimp [A]
    rw [compositionMatrix_eq, decode_row]
    have hh := decodeRow_bounds r.E x.n ((p.reverse[i.val]?).getD 0) j
    omega
  obtain ⟨k,c',hr,hk,hpc',hc',hrec⟩ :=
    fullWriter x A V hV hA c hpc hf.2.2.2.2.2.1 hf.1.2.1 hf.2.2.2.2.1
      (fun i j => by
        change c.mem (r.stack + 2*(i.val*x.n + (x.n-1-j.val))+1) = A i j
        have h := hf.2.2.2.2.2.2.2.2.2.2.2 i j (by rw [hp]; exact i.isLt)
        rw [show A = decode r.E x.t x.n p from compositionMatrix_eq ..]
        change c.mem (r.stack + 2*(i.val*x.n + (x.n-1-j.val))+1) =
          decode r.E x.t x.n p i j at h
        exact h) hf.2.1
  have mem (a : ℕ) (h : a ∉ fullOutputCells) : c'.mem a = c.mem a := hr.mem_eq_of_notMem h
  have keep : KeepsPrefix r p c c' := by
    intro a ha
    apply mem
    simp only [Finset.mem_Ico] at ha
    change fullStackStart x.t x.n+2 ≤ a ∧ _ at ha
    unfold fullOutputCells
    simp only [Finset.mem_union, Finset.mem_Ico]
    unfold fullStackStart candidateStart eliminationStart at ha
    omega
  apply finishWithWrites hr (by simpa only [hp] using hk)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : fullOutputCells.card ≤ 25)) _)
  refine ⟨hpc', searchState_of_mem hf hc' ?_ ?_ ?_ keep, keep, hrec⟩
  · intro a ha
    apply mem
    simp only [fullOutputCells, Finset.mem_union, Finset.mem_Ico]
    omega
  · exact mem 54 (by decide)
  · intro a ha _ _
    apply mem
    simp only [fullOutputCells, Finset.mem_union, Finset.mem_Ico]
    omega

/-- Both writers append one row-major record and preserve the search state. -/
theorem output_contract : OutputContract := ⟨fullOutputContract, pivotOutputContract⟩

end HadamardCount.Listing.Machine
