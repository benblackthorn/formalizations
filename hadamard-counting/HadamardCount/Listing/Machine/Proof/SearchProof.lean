/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Tactic

/-!
# The depth-first search

The prefix test, row scan and leaf runs share a space bound measured from the
start of the first run. The empty prefix starts the search and returns to halt.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions

variable {x : Instance} {r : Route x} {p : List ℕ} {c c₁ c₂ : Config}
open scoped Function

variable {L L' T T' S : ℕ} {Q Q' during guard : Config → Prop}

private theorem SearchWrites.mono (h : SearchWrites r p L c c₁) (hL : L ≤ L') :
    SearchWrites r p L' c c₁ := by
  intro a
  rcases h a with h | ⟨hw, hs | ⟨hp, hm, hb⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨hw, Or.inl hs⟩
  · exact Or.inr ⟨hw, Or.inr ⟨hp.trans_le hL, hm, hb⟩⟩

private theorem SearchWrites.trans (h : SearchWrites r p L c c₁)
    (h' : SearchWrites r p L c₁ c₂) : SearchWrites r p L c c₂ := by
  intro a
  rcases h' a with ⟨hm', hw'⟩ | h'
  · rcases h a with ⟨hm, hw⟩ | ⟨hw, hs | hl⟩
    · exact Or.inl ⟨hm'.trans hm, hw'.trans hw⟩
    · exact Or.inr ⟨hw'.mpr hw, Or.inl (by simpa only [hm'] using hs)⟩
    · exact Or.inr ⟨hw'.mpr hw, Or.inr (by simpa only [hm'] using hl)⟩
  · exact Or.inr h'

private theorem search_registers (r : Route x) (p : List ℕ) {a : ℕ}
    (ha : a ∈ Finset.Ico 31 56) :
    a ∈ r.cells ∧ a ∉ Finset.Ico r.stack (r.stack + 2 * (p.length * x.n)) := by
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ha), ?_⟩
  simp only [Finset.mem_Ico] at ha ⊢
  cases r <;> simp only [Route.stack, fullStackStart, candidateStart, eliminationStart,
    pivotStackStart] <;> omega

private theorem Agrees.searchRegisters {cells : Finset ℕ} (h : Agrees cells (2 ^ r.W - 1) c c₁)
    (subset : cells ⊆ Finset.Ico 31 56) :
    SearchWrites r p L c c₁ := by
  intro a
  rcases h a with hs | ⟨ha, hw, hv⟩
  · exact Or.inl hs
  · have hb : bits (c₁.mem a) ≤ r.W := by
      unfold bits
      apply Nat.size_le.mpr
      have hp : 0 < 2 ^ r.W := by positivity
      omega
    exact Or.inr ⟨hw, Or.inl ⟨(search_registers r p (subset ha)).1,
      (search_registers r p (subset ha)).2,
      Nat.add_le_add_right hb 1⟩⟩

private theorem Agrees.leafRegisters (h : Agrees (Phase.leaf.cells x.t x.n)
    (2 ^ Leaf.leafWordBits x.t x.n x.b x.bc - 1) c c₁) (hL : 0 < L) :
    SearchWrites r p L c c₁ := by
  intro a
  rcases h a with hs | ⟨ha, hw, hv⟩
  · exact Or.inl hs
  · have hb : bits (c₁.mem a) ≤ Leaf.leafWordBits x.t x.n x.b x.bc := by
      unfold bits
      apply Nat.size_le.mpr
      have hp : 0 < 2 ^ Leaf.leafWordBits x.t x.n x.b x.bc := by positivity
      omega
    exact Or.inr ⟨hw, Or.inr ⟨hL, ha, Nat.add_le_add_right hb 1⟩⟩

/-- The space bound counts each cell once in each region at its own width. -/
private theorem SearchWrites.space_le (h : SearchWrites r p L c c₁)
    (hL : 0 < L → (Phase.leaf.cells x.t x.n).card *
      (Leaf.leafWordBits x.t x.n x.b x.bc + 1) ≤ L) :
    space x.input x.size c₁ ≤ space x.input x.size c + (r.W + 1) * r.cells.card + L := by
  let F := Phase.leaf.cells x.t x.n
  let b := Leaf.leafWordBits x.t x.n x.b x.bc + 1
  let f (a : ℕ) :=
    (if a ∈ c.written then cellBits (c.mem a) else 0) +
    (if a ∈ r.cells then r.W + 1 else 0) + (if 0 < L ∧ a ∈ F then b else 0)
  let A := c.written ∪ r.cells ∪ F
  have hsub : c₁.written ⊆ A := by
    intro a ha
    rcases h a with ⟨-, hw⟩ | ⟨-, ⟨hs, -, -⟩ | ⟨-, hl, -⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hw.mp ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
    · exact Finset.mem_union_right _ hl
  have hpoint : ∀ a ∈ c₁.written, cellBits (c₁.mem a) ≤ f a := by
    intro a ha
    rcases h a with ⟨hm, hw⟩ | ⟨-, ⟨hs, -, hb⟩ | ⟨hpos, hl, hb⟩⟩
    · simp only [f, hm, hw.mp ha, ↓reduceIte]
      omega
    · simp only [f, hs, ↓reduceIte]
      omega
    · have hl' : a ∈ F := hl
      simp only [f, ite_eq_left (And.intro hpos hl')]
      dsimp [b]
      omega
  have hsum := Finset.sum_le_sum hpoint |>.trans
    (Finset.sum_le_sum_of_subset hsub (f := f))
  have hc : c.written ⊆ A := fun _ ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hs : r.cells ⊆ A := fun _ ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ ha)
  have hf : F ⊆ A := fun _ ha => Finset.mem_union_right _ ha
  have hsum' : ∑ a ∈ A, f a ≤
      (∑ a ∈ c.written, cellBits (c.mem a)) + (r.W + 1) * r.cells.card + L := by
    simp only [f, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hc]
    · have hs' : (∑ a ∈ A, if a ∈ r.cells then r.W + 1 else 0) =
          r.cells.card * (r.W + 1) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
        simp
      rw [hs', Nat.mul_comm]
      by_cases hpos : 0 < L
      · simp only [hpos, true_and]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hf]
        simpa [F, b] using hL hpos
      · simp [hpos]
  unfold space
  simpa only [Nat.add_assoc] using Nat.add_le_add_left (hsum.trans hsum')
    (∑ a ∈ Finset.range x.size, cellBits (x.input a))

private theorem meter_high (r : Route x) (d : ℕ) (p : List ℕ) :
    stackFrameWords r.rows x.n x.D p ≤ (r.meter d p).high := by
  have aux {m : ℕ} {σ : Type} (G : ZMat m m) (E : ℕ)
      (emit : List ℕ → σ → σ) (s : σ) :
      stackFrameWords m x.n x.D p ≤ (Search.run E x.n x.D G emit d p s).high := by
    cases d with
    | zero => exact le_rfl
    | succ d =>
      rw [Search.run]
      split <;> dsimp only <;> omega
  cases r with
  | full =>
    exact aux x.G (Route.full (x := x)).E (fun q s =>
      compositionMatrix (Route.full (x := x)).E x.t x.n q :: s) []
  | pivot P => exact aux _ _ _ _

private theorem leaf_cells_space (P : Plan x.t) (A : ZMat P.r x.n) :
    (Phase.leaf.cells x.t x.n).card * (Leaf.leafWordBits x.t x.n x.b x.bc + 1) ≤
      Leaf.leafSpace P x.D x.E x.b x.bc A := by
  have h := (Finset.card_union_le (s := Finset.Ico 104 128)
    (t := Finset.Ico (candidateStart x.t x.n) (fullStackStart x.t x.n)))
  simp only [Nat.card_Ico, fullStackStart, Nat.add_sub_cancel_left] at h
  change (Phase.leaf.cells x.t x.n).card ≤ 24 + x.t * x.n at h
  unfold Leaf.leafSpace
  rw [Nat.mul_comm (Phase.leaf.cells x.t x.n).card]
  apply Nat.mul_le_mul_left
  omega

private theorem leaf_space_pos (P : Plan x.t) (A : ZMat P.r x.n) :
    0 < Leaf.leafSpace P x.D x.E x.b x.bc A := by
  unfold Leaf.leafSpace
  positivity

private theorem SearchSegment.mapGuard (h : SearchSegment r p L c T S Q during)
    (hguard : ∀ q, during q → guard q) : SearchSegment r p L c T S Q guard := by
  obtain ⟨k, c', hr, hw, hpost, hg⟩ := h
  exact ⟨k, c', hr, hw, hpost, fun j hj => hguard _ (hg j hj)⟩

private theorem SearchSegment.rebound {S' : ℕ} (h : SearchSegment r p L c T S Q during)
    (ht : T ≤ T') (hL : L ≤ L')
    (hspace : ∀ c', SearchWrites r p L' c c' → space x.input x.size c' ≤ S')
    (hq : ∀ c', Q c' → Q' c') : SearchSegment r p L' c T' S' Q' during := by
  obtain ⟨k, c', hw, hf, hpost, hg⟩ := h
  exact ⟨k, c', ⟨hw.reach, hw.defined, hw.time_le.trans ht,
    fun j hj => hspace _ ((hf j hj).mono hL)⟩,
    fun j hj => (hf j hj).mono hL, hq c' hpost, hg⟩

/-- Consecutive runs stay within the same write bounds from the start of the first run. -/
private theorem SearchSegment.follow {S₁ : ℕ} (h : SearchSegment r p L c T S₁ Q during)
    (nextRun : ∀ c', Q c' → ∃ S₂, SearchSegment r p L c' T' S₂ Q' during)
    (hspace : ∀ c', SearchWrites r p L c c' → space x.input x.size c' ≤ S) :
    SearchSegment r p L c (T + T') S Q' during := by
  obtain ⟨k, c', hw, hf, hq, hg⟩ := h
  obtain ⟨_, j, c'', hw', hf', hq', hg'⟩ := nextRun _ hq
  have joined (i : ℕ) (hi : i ≤ k + j) :
      SearchWrites r p L c ((next listingProgram x.input)^[i] c) := by
    by_cases hk : i ≤ k
    · exact hf i hk
    · obtain ⟨u, rfl⟩ : ∃ u, i = k + u := ⟨i - k, by omega⟩
      rw [iterate_shift, hw.reach]
      exact (hw.reach ▸ hf k le_rfl).trans (hf' u (by omega))
  have w₁ : Within listingProgram x.input x.size c k T S c' :=
    ⟨hw.reach, hw.defined, hw.time_le, fun i hi => hspace _ (joined i (by omega))⟩
  have w₂ : Within listingProgram x.input x.size c' j T' S c'' := by
    refine ⟨hw'.reach, hw'.defined, hw'.time_le, fun i hi => ?_⟩
    have hh := joined (k + i) (by omega)
    rw [iterate_shift, hw.reach] at hh
    exact hspace _ hh
  refine ⟨k + j, c'', w₁.trans w₂, joined, hq', ?_⟩
  intro i hi
  by_cases hk : i < k
  · exact hg i hk
  · obtain ⟨u, rfl⟩ : ∃ u, i = k + u := ⟨i - k, by omega⟩
    rw [iterate_shift, hw.reach]
    exact hg' u (by omega)

private def routeGramBase {x : Instance} : Route x → ℕ
  | .full => 4
  | .pivot _ => pivotGramBase

private def routeGramLoad {x : Instance} : Route x → ℕ → Address → Instruction
  | .full => .loadInput
  | .pivot _ => .load

private theorem body_fetch {x : Instance} (r : Route x) {j : ℕ} {i : Instruction}
    (hj : j < 78)
    (h : (Code.Search.searchBody r.bodyAt (routeGramBase r) (routeGramLoad r))[j]? = some i) :
    listingProgram[r.bodyAt + j]? = some i := by
  cases r with
  | full =>
    have he := fullSearch_placed (Code.Search.fullStart.length + j) (by change 2 + j < 95; omega)
    rw [← Nat.add_assoc] at he
    refine he.trans ?_
    change (Code.Search.fullStart ++
      Code.Search.searchBody _ _ _ ++ _)[Code.Search.fullStart.length + j]? = _
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by change j < 78; exact hj)]
    exact h
  | pivot P =>
    have he := pivotSearch_placed (Code.Search.pivotStart.length + j) (by change 5 + j < 99; omega)
    rw [← Nat.add_assoc] at he
    refine he.trans ?_
    change (Code.Search.pivotStart ++
      Code.Search.searchBody _ _ _ ++ _)[Code.Search.pivotStart.length + j]? = _
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by change j < 78; exact hj)]
    exact h

/-- If a segment stays at one depth and ends at neither destination of the return
instruction, it cannot execute that instruction. -/
theorem guard_of_fixed_depth {k : ℕ}
    (hr : Within listingProgram x.input x.size c k T S c₁)
    (hd : ∀ j ≤ k, ((next listingProgram x.input)^[j] c).mem Reg.depth = p.length)
    (he : c₁.pc ≠ r.bodyAt + 72 ∧ c₁.pc ≠ Code.Search.halt r.bodyAt) :
    ∀ j < k, BeforeSearchReturn r.bodyAt p.length ((next listingProgram x.input)^[j] c) := by
  intro j hj
  let q := (next listingProgram x.input)^[j] c
  have hq : q.mem Reg.depth = p.length := hd j hj.le
  refine ⟨le_of_eq hq.symm, fun hp => ?_⟩
  change q.pc = Code.Search.returnToParent r.bodyAt at hp
  exfalso
  let a := next listingProgram x.input q
  have ha : (next listingProgram x.input)^[j + 1] c = a := by
    rw [Function.iterate_succ_apply']
  have f₁ : listingProgram[q.pc]? =
      some (.jumpIf .eq (reg Reg.depth) (lit 0) (Code.Search.halt r.bodyAt)) := by
    rw [hp]
    exact body_fetch r (j := 71) (by decide) (by cases r <;> rfl)
  have hpc : a.pc = if p.length = 0 then Code.Search.halt r.bodyAt else r.bodyAt + 72 := by
    unfold a next step
    rw [f₁]
    simp [Instruction.exec, Comparison.holds, Operand.val, hq, hp, Code.Search.returnToParent,
      Nat.add_assoc]
  have hn : j + 1 < k := by
    by_contra! h
    have h' : j + 1 = k := by omega
    rw [h', hr.reach] at ha
    rw [← ha] at hpc
    split at hpc
    · exact he.2 hpc
    · exact he.1 hpc
  by_cases hz : p.length = 0
  · rw [ite_eq_left hz] at hpc
    have f : listingProgram[a.pc]? = some .halt := by
      rw [hpc]
      exact body_fetch r (j := 77) (by decide) (by cases r <;> rfl)
    have h := hr.defined (j + 1) hn
    rw [ha] at h
    simp [step, f, Instruction.exec] at h
  · rw [ite_eq_right hz] at hpc
    have f : listingProgram[a.pc]? = some (.compute .sub Reg.depth (reg Reg.depth) (lit 1)) := by
      rw [hpc]
      exact body_fetch r (j := 72) (by decide) (by cases r <;> rfl)
    have hnext : (next listingProgram x.input a).mem Reg.depth = (p.length : ℤ) - 1 := by
      have hm := hd (j + 1) hn.le
      rw [ha] at hm
      simp [next, step, f, Instruction.exec, ArithOp.apply, Operand.val, Config.write, hm]
    have h := hd (j + 2) (by omega)
    rw [show j + 2 = j + 1 + 1 by omega, Function.iterate_succ_apply', ha, hnext] at h
    omega

private theorem SegmentWithWrites.toSearchSegment {cells : Finset ℕ} {W : ℕ}
    (h : SegmentWithWrites x c T S W cells Q)
    (writes : ∀ ⦃a b : Config⦄, Agrees cells (2 ^ W - 1) a b → SearchWrites r p L a b)
    (depthCell : Reg.depth ∉ cells) (hd : c.mem Reg.depth = p.length)
    (hexit : ∀ q, Q q → q.pc ≠ r.bodyAt + 72 ∧ q.pc ≠ Code.Search.halt r.bodyAt) :
    SearchSegment r p L c T S Q
      (fun q => BeforeSearchReturn r.bodyAt p.length q ∧ q.mem Reg.depth = p.length) := by
  obtain ⟨k, c', hw, hf, hq⟩ := h
  have fixed j (hj : j ≤ k) :=
    ((hf j hj Reg.depth).resolve_right (fun hm => depthCell hm.1)).1.trans hd
  exact ⟨k, c', hw, fun j hj => writes (hf j hj), hq, fun j hj =>
    ⟨guard_of_fixed_depth hw fixed (hexit c' hq) j hj, fixed j hj.le⟩⟩

private theorem KeepsPrefix.trans (h : KeepsPrefix r p c c₁)
    (h' : KeepsPrefix r p c₁ c₂) : KeepsPrefix r p c c₂ :=
  fun a ha => (h' a ha).trans (h a ha)

private theorem meter_rejected (r : Route x) (d : ℕ) (p : List ℕ)
    (h : prefixTestPasses r.E x.n x.D r.gram p = false) :
    r.meter d p = ⟨⟨[], 0, 0⟩, charge r.rows x.n x.D p, stackFrameWords r.rows x.n x.D p⟩ := by
  have aux {m : ℕ} {σ : Type} (G : ZMat m m) (E : ℕ)
      (emit : List ℕ → σ → σ) (s : σ)
      (h : prefixTestPasses E x.n x.D G p = false) :
      Search.run E x.n x.D G emit d p s =
        ⟨s, charge m x.n x.D p, stackFrameWords m x.n x.D p⟩ := by
    cases d <;> simp only [Search.run, h, Bool.false_eq_true, ite_false]
  cases r with
  | full =>
    dsimp only [Route.meter]
    rw [aux x.G (Route.full (x := x)).E _ [] h]
    rfl
  | pivot P => exact aux (Route.pivot P).gram _ _ _ h

private theorem meter_charge (r : Route x) (d : ℕ) (p : List ℕ) :
    charge r.rows x.n x.D p ≤ (r.meter d p).spent := by
  have seed_le {m : ℕ} {σ : Type} (G : ZMat m m) (E : ℕ)
      (emit : List ℕ → σ → σ) (s : σ) :
      charge m x.n x.D p ≤ (Search.run E x.n x.D G emit d p s).spent := by
    cases d with
    | zero => exact le_rfl
    | succ d =>
      let f (i : ℕ) (a : MeteredSearch σ) :=
        addChild (fun j => Search.run E x.n x.D G emit d (j :: p)) i a
      let g (i : ℕ) (a : MeteredSearch σ) :=
        if Search.rowNormSq E x.n i = Search.nextTarget G p then f i a else a
      let seed : MeteredSearch σ := ⟨s, charge m x.n x.D p + Search.diagonalAccess p, 0⟩
      have hs (k : ℕ) (a : MeteredSearch σ) : a.spent ≤ (scan g k a).spent := by
        induction k generalizing a with
        | zero => exact le_rfl
        | succ k ih =>
          change a.spent ≤ (scan g k (g k a)).spent
          refine le_trans ?_ (ih (g k a))
          dsimp [g]
          split
          · exact Nat.le_add_left _ _
          · exact le_rfl
      simp only [Search.run]
      split
      · change _ ≤ (Search.scanRow E f x.n 0 (Search.nextTarget G p) seed).ops + _
        have hz : (Search.scanRow E f x.n 0 (Search.nextTarget G p) seed).outputState =
            scan g (radix E ^ x.n) seed := by
          rw [(Search.scanRoot E x.n _ f seed).1, Search.row_eq_filtered, RowScan.rowScan_eq]
        rw [hz]
        calc
          charge m x.n x.D p ≤ seed.spent := Nat.le_add_right _ _
          _ ≤ (scan g (radix E ^ x.n) seed).spent := hs _ _
          _ ≤ _ := Nat.le_add_left _ _
      · exact le_rfl
  cases r
  · exact seed_le x.G (Route.full (x := x)).E (fun q s =>
      compositionMatrix (Route.full (x := x)).E x.t x.n q :: s) []
  · exact seed_le _ _ _ _

/-- A positive leaf charge covers all leaf cells at their width. -/
private theorem meter_leaf_space (r : Route x) (d : ℕ) (p : List ℕ)
    (hp : 0 < (r.meter d p).outputState.high) :
    (Phase.leaf.cells x.t x.n).card * (Leaf.leafWordBits x.t x.n x.b x.bc + 1) ≤
      (r.meter d p).outputState.high := by
  cases r with
  | full => exact (Nat.not_lt_zero _ hp).elim
  | pivot P =>
    let r := Route.pivot P
    let H := (Phase.leaf.cells x.t x.n).card * (Leaf.leafWordBits x.t x.n x.b x.bc + 1)
    let good (a : Output.Charges (List (ZMat x.t x.n))) := 0 < a.high → H ≤ a.high
    let emit (q : List ℕ) := Output.meteredWrite P x.D x.E x.bc x.G List.cons
      (compositionMatrix r.E r.rows x.n q)
    have he (q : List ℕ) (a : Output.Charges (List (ZMat x.t x.n))) : good (emit q a) := by
      intro _
      exact (leaf_cells_space P _).trans (le_max_left _ _)
    let ok := prefixTestPasses r.E x.n x.D r.gram
    let nCodes := radix r.E ^ x.n
    have invariant (d : ℕ) (q : List ℕ) (a : Output.Charges (List (ZMat x.t x.n)))
        (ha : good a) : good (search nCodes ok emit d q a) := by
      induction d generalizing q a with
      | zero =>
        simp only [search]
        split
        · exact he _ _
        · exact ha
      | succ d ih =>
        simp only [search]
        split
        · have loop (k : ℕ) (s : Output.Charges (List (ZMat x.t x.n))) (hs : good s) :
              good (scan (fun i b => search nCodes ok emit d (i :: q) b) k s) := by
            induction k generalizing s with
            | zero => exact hs
            | succ k ihk => exact ihk _ (ih _ _ hs)
          exact loop _ a ha
        · exact ha
    suffices good (Search.run r.E x.n x.D r.gram emit d p ⟨[],0,0⟩).outputState from this hp
    rw [(Search.run_spec r.E x.n x.D r.gram emit d p ⟨[],0,0⟩).1]
    exact invariant d p _ (fun h => (Nat.not_lt_zero _ h).elim)

private theorem SearchSegment.mapPost (h : SearchSegment r p L c T S Q during)
    (hq : ∀ c', Q c' → Q' c') : SearchSegment r p L c T S Q' during := by
  obtain ⟨k, c', hw, hf, hh, hg⟩ := h
  exact ⟨k, c', hw, hf, hq c' hh, hg⟩

/-- Postcondition at `returnToParent` preserving the search prefix and appending `records`. -/
@[expose] def Returns (r : Route x) (p : List ℕ) (c : Config)
    (records : List (List ℤ)) (c' : Config) : Prop :=
  c'.pc = Code.Search.returnToParent r.bodyAt ∧ SearchState r p c' ∧ KeepsPrefix r p c c' ∧
    c'.records = c.records ++ records

theorem visitLeaf_run (leaf : LeafCheckContract) (output : OutputContract)
    (hpc : c.pc = Code.Search.visitLeaf r.bodyAt) (hf : SearchState r p c)
    (hlen : p.length = r.rows) (hpass : prefixTestPasses r.E x.n x.D r.gram p = true) :
    let z := r.meter 0 p
    SearchSegment r p z.outputState.high c
      ((r.W + 1)^2 * outputWork p.length r.rows x.n + z.outputState.spent)
      (space x.input x.size c + (r.W + 1) * z.high + z.outputState.high)
      (Returns r p c (z.outputState.outputState.map rowMajor).reverse)
      (fun q => BeforeSearchReturn r.bodyAt p.length q ∧ q.mem Reg.depth = p.length) := by
  cases r with
  | full =>
    let r := Route.full (x := x)
    have hz : r.meter 0 p = ⟨⟨[compositionMatrix r.E x.t x.n p], 0, 0⟩,
        charge r.rows x.n x.D p, stackFrameWords r.rows x.n x.D p⟩ := by
      simp only [Route.meter, Search.run]
      change (⟨⟨(if prefixTestPasses r.E x.n x.D r.gram p then _ else _), 0, 0⟩, _, _⟩ :
        MeteredSearch (Output.Charges (List (ZMat x.t x.n)))) = _
      rw [ite_eq_left hpass]
      rfl
    dsimp only
    change SearchSegment r p (r.meter 0 p).outputState.high c _ _ _
      (fun q => BeforeSearchReturn r.bodyAt p.length q ∧ q.mem Reg.depth = p.length)
    rw [hz]
    have run := (output.1 x p c hpc hf hlen).toSearchSegment (r := r) (p := p) (L := 0)
      (fun {_ _} h => h.searchRegisters (by simp [Finset.subset_iff]; omega)) (by decide)
      hf.2.2.2.2.2.2.1 (fun _ h => by
        rw [h.1]
        change r.bodyAt + 71 ≠ r.bodyAt + 72 ∧ r.bodyAt + 71 ≠ r.bodyAt + 77
        omega)
    exact run.rebound
      (Nat.le_add_right _ _) le_rfl
      (fun c' hw => (hw.space_le (fun h => (Nat.not_lt_zero _ h).elim)).trans
        (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (stackWords_cells r p)) _) _))
      (fun c' h => by
        simpa only [Returns, List.map_cons, List.map_nil, List.reverse_singleton] using h)
  | pivot P =>
    let r := Route.pivot P
    let A := compositionMatrix r.E P.r x.n p
    let L := Leaf.leafSpace P x.D x.E x.b x.bc A
    let W := Leaf.leafWordBits x.t x.n x.b x.bc
    let a := (W + 1)^2 * Leaf.accessOps x.t x.n * (Leaf.test P x.D x.E A).ops 0
    let b := (W + 1)^2 * Leaf.accessOps x.t x.n * Leaf.outputOps x.t x.n P.r
    have hL := leaf_space_pos P A
    have hz : r.meter 0 p = ⟨Output.meteredWrite P x.D x.E x.bc x.G List.cons A ⟨[],0,0⟩,
        charge r.rows x.n x.D p, stackFrameWords r.rows x.n x.D p⟩ := by
      simp only [r, Route.meter, Search.run, ite_eq_left hpass]
      rfl
    have hcert : P.Certified x.n x.G := Elimination.certifiedPlan_sound hf.1.1.2.2.1
    have hspace (c' : Config) (hw : SearchWrites r p L c c') :
        space x.input x.size c' ≤ space x.input x.size c + (r.W + 1) *
          stackFrameWords r.rows x.n x.D p + L :=
      (hw.space_le (fun _ => leaf_cells_space P A)).trans
        (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (stackWords_cells r p)) _) _)
    have hcost : Leaf.leafTime P x.D x.E x.b x.bc A = a + b := by
      simp only [Leaf.leafTime, Leaf.leafOps, a, b, W, Nat.mul_add]
    dsimp only
    change SearchSegment r p (r.meter 0 p).outputState.high c _ _ _
      (fun q => BeforeSearchReturn r.bodyAt p.length q ∧ q.mem Reg.depth = p.length)
    rw [hz]
    simp only [Output.meteredWrite, Nat.add_zero, max_zero, hcost]
    have fixed := leaf x P p c hpc hf hlen hpass
    change SearchSegment r p L c a _ _ (fun q => q.mem Reg.depth = p.length) at fixed
    obtain ⟨k, d, hd, hw, post, hconst⟩ := fixed
    have hold : ∀ j ≤ k, ((next listingProgram x.input)^[j] c).mem Reg.depth = p.length := by
      intro j hj
      rcases hj.lt_or_eq with hj | rfl
      · exact hconst j hj
      · rw [hd.reach]
        exact post.1.2.2.2.2.2.2.1
    have exit : d.pc ≠ r.bodyAt + 72 ∧ d.pc ≠ Code.Search.halt r.bodyAt := by
      have h := post.2.2.2
      change (match Leaf.checked P x.D x.E x.G A with
        | none => d.pc = Code.Search.returnToParent r.bodyAt
        | some M => d.pc = Code.Leaf.startOutput leafAt ∧ HoldsCandidate M d ∧
          d.mem Reg.leafCells = x.t * x.n) at h
      split at h
      · rw [h]
        change r.bodyAt + 71 ≠ r.bodyAt + 72 ∧ r.bodyAt + 71 ≠ r.bodyAt + 77
        omega
      · rw [h.1]
        change Code.Leaf.startOutput leafAt ≠
            (pivotSearchAt + Code.Search.pivotStart.length) + 72 ∧
          Code.Leaf.startOutput leafAt ≠
            Code.Search.halt (pivotSearchAt + Code.Search.pivotStart.length)
        rw [leafAt_eq, pivotSearchAt_eq]
        decide
    have h : SearchSegment r p L c a _ (fun q =>
        SearchState r p q ∧ KeepsPrefix r p c q ∧ q.records = c.records ∧
        match Leaf.checked P x.D x.E x.G A with
        | none => q.pc = Code.Search.returnToParent r.bodyAt
        | some M => q.pc = Code.Leaf.startOutput leafAt ∧ HoldsCandidate M q ∧
          q.mem Reg.leafCells = x.t * x.n)
        (fun q => BeforeSearchReturn r.bodyAt p.length q ∧ q.mem Reg.depth = p.length) :=
      ⟨k, d, hd, hw, post, fun j hj => ⟨guard_of_fixed_depth hd hold exit j hj, hold j hj.le⟩⟩
    cases he : Leaf.checked P x.D x.E x.G A with
    | none =>
      refine h.rebound (by omega) le_rfl hspace ?_
      rintro c' ⟨hkeep, hk, hrec, he'⟩
      rw [he] at he'
      exact ⟨he', hkeep, hk, by simpa [Output.write, he] using hrec⟩
    | some M =>
      have hm := (Plan.checked_iff hcert A M).mp ((Leaf.checked_eq ..).symm.trans he)
      have hbound (i : Fin x.t) (j : Fin x.n) : (M i j).natAbs ≤ x.E := by
        have h := (hm.2.2 i j).2
        change -(x.E : ℤ) ≤ M i j ∧ M i j ≤ x.E at h
        omega
      have h' : SearchSegment r p L c (a + b) _ (Returns r p c [rowMajor M])
          (fun q => BeforeSearchReturn r.bodyAt p.length q ∧ q.mem Reg.depth = p.length) :=
        h.follow (T' := b) (fun c' ⟨hkeep, hk, hrec, he'⟩ => by
          rw [he] at he'
          obtain ⟨hpc', hM, hlen'⟩ := he'
          have ho := (output.2 x P p c' M hpc' hkeep hM hlen' hbound).toSearchSegment
            (r := r) (p := p) (L := L) (fun {_ _} h => h.leafRegisters hL)
            (by simp [Phase.cells, Phase.registerBounds, Phase.arrays, Reg.depth, Finset.mem_Ico,
              candidateStart, eliminationStart]; omega)
            hkeep.2.2.2.2.2.2.1 (fun _ h => by
        rw [h.1]
        change r.bodyAt + 71 ≠ r.bodyAt + 72 ∧ r.bodyAt + 71 ≠ r.bodyAt + 77
        omega)
          exact ⟨_, ho.mapPost
            (fun c'' ⟨hp'', hf'', hk', hr⟩ => ⟨hp'', hf'', hk.trans hk', hr.trans
              (congrArg (· ++ [rowMajor M]) hrec)⟩)⟩)
          hspace
      exact h'.rebound (by omega) le_rfl hspace (fun c' h => by
        simpa [Returns, Output.write, he] using h)

/-- A tested row either returns, visits a leaf or runs the next row scan. -/
theorem searchInduction : SearchInductionContract := by
  intro node leaf output
  have step (d : ℕ) (scanAt : ∀ e, d = e + 1 → ScanAt e) : TreeAt d := by
    intro x r p w c hp hf hrow hl
    let q := w :: p
    let C := charge r.rows x.n x.D q
    let U := outputWork q.length r.rows x.n
    let K := (r.W + 1)^2
    let z := r.meter d q
    have hC : U ≤ C := by unfold C U charge; omega
    have hcz : C ≤ z.spent := meter_charge r d q
    have h := (node x r p w c hp hf hrow).toSearchSegment (r := r) (p := q)
      (L := z.outputState.high)
      (fun {_ _} h => h.searchRegisters (by simp [Finset.subset_iff]; omega)) (by decide)
      hf.2.2.2.2.2.2.1 (fun _ h => by
        rw [h.2.2.2]
        by_cases ht : prefixTestPasses r.E x.n x.D r.gram (w :: p) = true
        · by_cases hl : p.length + 1 = r.rows <;>
            simp [ht, hl, Code.Search.visitLeaf, Code.Search.startScan, Code.Search.halt]
        · simp [ht, Code.Search.returnToParent, Code.Search.halt])
    have h := h.mapGuard (fun _ h => h.1)
    change SearchSegment r q z.outputState.high c (K * (C - U)) _ _
      (BeforeSearchReturn r.bodyAt q.length) at h
    let R := Returns r q c (z.outputState.outputState.map rowMajor).reverse
    change SearchSegment r q z.outputState.high c (K * z.spent + z.outputState.spent)
      (space x.input x.size c + (r.W + 1) * z.high + z.outputState.high) R
      (BeforeSearchReturn r.bodyAt q.length)
    by_cases pass : prefixTestPasses r.E x.n x.D r.gram q = true
    · cases d with
      | zero =>
        have hlen : q.length = r.rows := by simpa [q] using hl
        have hleaf (c' : Config) (h' : SearchState r q c') (hp' : c'.pc =
            Code.Search.visitLeaf r.bodyAt) := visitLeaf_run leaf output hp' h' hlen pass
        have hL := meter_leaf_space r 0 q
        have hspace (c' : Config) (h' : SearchWrites r q z.outputState.high c c') :
            space x.input x.size c' ≤ space x.input x.size c + (r.W + 1) * z.high +
              z.outputState.high :=
          (h'.space_le hL).trans (Nat.add_le_add_right (Nat.add_le_add_left
            (Nat.mul_le_mul_left _ ((stackWords_cells r q).trans (meter_high r 0 q))) _) _)
        have hr := h.follow (Q' := R) (T' := K * U + z.outputState.spent)
          (fun c' ⟨hkeep, hk, hrec, hp'⟩ => by
          rw [ite_eq_left (show prefixTestPasses r.E x.n x.D r.gram (w :: p) = true from pass),
            ite_eq_left (show p.length + 1 = r.rows from hlen)] at hp'
          exact ⟨_, ((hleaf c' hkeep hp').mapGuard (fun _ h => h.1)).mapPost
            (fun c'' ⟨hp'', hf'', hk', hr⟩ =>
              ⟨hp'', hf'', hk.trans hk', hr.trans (congrArg (· ++ _) hrec)⟩)⟩)
          hspace
        refine hr.rebound ?_ le_rfl hspace (fun _ h => h)
        rw [← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hC]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcz) _
      | succ d =>
        have hnot : p.length + 1 ≠ r.rows := by simp only [List.length_cons] at hl; omega
        have hspace (c' : Config) (hw : SearchWrites r q z.outputState.high c c') :
            space x.input x.size c' ≤ space x.input x.size c + (r.W + 1) * z.high +
              z.outputState.high :=
          (hw.space_le (meter_leaf_space r (d + 1) q)).trans
            (Nat.add_le_add_right (Nat.add_le_add_left
              (Nat.mul_le_mul_left _ ((stackWords_cells r q).trans (meter_high r (d + 1) q))) _) _)
        have hr := h.follow (Q' := R) (T' := K * (z.spent - C) + z.outputState.spent)
          (fun c' ⟨hkeep, hk, hrec, hp'⟩ => by
          rw [ite_eq_left (show prefixTestPasses r.E x.n x.D r.gram (w :: p) = true from pass),
            ite_eq_right hnot] at hp'
          exact ⟨_, (scanAt d rfl x r q c' hp' hkeep pass hl).mapPost
            (fun c'' ⟨hp'', hf'', hk', hr⟩ =>
              ⟨hp'', hf'', hk.trans hk', hr.trans (congrArg (· ++ _) hrec)⟩)⟩)
          hspace
        refine hr.rebound ?_ le_rfl hspace (fun _ h => h)
        rw [← Nat.add_assoc, ← Nat.mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    · dsimp only [R]
      have hfalse : prefixTestPasses r.E x.n x.D r.gram q = false := Bool.eq_false_iff.mpr pass
      have hz := meter_rejected r d q hfalse
      change SearchSegment r q z.outputState.high c (K * z.spent + z.outputState.spent)
        (space x.input x.size c + (r.W + 1) * z.high + z.outputState.high) _
        (BeforeSearchReturn r.bodyAt q.length)
      dsimp only [z]
      rw [hz]
      have hL : z.outputState.high = 0 := congrArg (fun z => z.outputState.high) hz
      have hspace (c' : Config) (hw : SearchWrites r q 0 c c') :
          space x.input x.size c' ≤ space x.input x.size c + (r.W + 1) *
            stackFrameWords r.rows x.n x.D q + 0 :=
        (hw.space_le (by omega)).trans (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (stackWords_cells r q)) _) _)
      rw [hL] at h
      exact h.rebound ((Nat.mul_le_mul_left K (Nat.sub_le C U)).trans (Nat.le_add_right _ _))
        le_rfl hspace (fun c' ⟨hf', hk, hr, hp'⟩ => by
          rw [ite_eq_right (show ¬ prefixTestPasses r.E x.n x.D r.gram (w :: p) = true by
            rw [hfalse]; decide)] at hp'
          exact ⟨hp', hf', hk, by simpa using hr⟩)
  exact ⟨step 0 (by intro; omega), fun d _ hs => step (d + 1) (fun e he => by
    have h : d = e := by omega
    subst e
    exact hs)⟩

/-- Register addresses allocated to the search phase. -/
abbrev searchRegs : Finset ℕ := Finset.Ico 31 56

/-- The initial sizes and addresses fit the search word width. The width also admits
`1024`, the bound used to check jump targets. -/
private theorem root_bounds (r : Route x) :
    let V := 2 ^ r.W - 1
    1024 ≤ V ∧ r.rows ≤ V ∧ 2 * x.n ≤ V ∧ r.stack + 2 * x.n ≤ V ∧
      pivotMatrixStart x.n ≤ V ∧ x.n * x.n ≤ V := by
  let M := max r.rows x.n
  let B := 2 ^ (2 * M)
  have hpow : 2 ^ M * 2 ^ M = B := by dsimp only [B]; rw [two_mul, pow_add]
  have hM : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hg : r.rows ≤ 2 ^ M := (le_max_left _ _).trans hM
  have hn : x.n ≤ 2 ^ M := (le_max_right _ _).trans hM
  have hgg : r.rows * r.rows ≤ B := hpow ▸ Nat.mul_le_mul hg hg
  have hnn : x.n * x.n ≤ B := hpow ▸ Nat.mul_le_mul hn hn
  have hgn : r.rows * x.n ≤ B := hpow ▸ Nat.mul_le_mul hg hn
  have hpow' : 2 ^ M ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have hb₀ : r.rows ≤ B := hg.trans hpow'
  have hb₁ : x.n ≤ B := hn.trans hpow'
  have he : 2 * M + 11 ≤ r.W := by
    change 2 * max r.rows x.n + 11 ≤ Instructions.wordBits r.rows x.n (gramBits r.gram)
    unfold Instructions.wordBits coreWidth
    have hm := Nat.mul_le_mul_right x.n (show 2 ≤ gramBits r.gram + 2 by omega)
    omega
  have hwide : 2048 * B ≤ 2 ^ r.W := by
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) he
    rw [pow_add] at hh
    simpa only [B, Nat.mul_comm, show 2 ^ (11 : ℕ) = (2048 : ℕ) by decide] using hh
  have hs : r.stack ≤ 134 + 12 * B := by
    cases r with
    | full =>
      change x.t * x.t ≤ B at hgg
      change x.t * x.n ≤ B at hgn
      change x.t ≤ B at hb₀
      simp only [Route.stack, fullStackStart, candidateStart, eliminationStart]
      rw [Nat.mul_assoc 4, Nat.mul_assoc 5]
      omega
    | pivot P =>
      simp only [Route.stack, pivotStackStart]
      rw [Nat.mul_assoc 2]
      omega
  simp only [pivotMatrixStart, pivotGramBase]
  omega

/-- The row size, depth, stack base and cursor at the empty prefix, with the pivot matrix
base on the pivot route. -/
@[expose] def RootRegisters (r : Route x) (c : Config) : Prop :=
  c.mem Reg.rowCells = 2 * x.n ∧ c.mem Reg.stackBase = r.stack ∧
    c.mem Reg.depth = 0 ∧ c.mem Reg.rowBase = r.stack ∧
    c.mem Reg.rowEnd = (r.stack : ℤ) + 2 * x.n - 2 ∧
    c.mem Reg.levelAddress = (r.stack : ℤ) - 2 ∧
    match r with
    | .full => True
    | .pivot _ => c.mem Reg.pivotMatrixBase = pivotMatrixStart x.n

private theorem readySearch_keep (h : r.readyToSearch c)
    (hm : ∀ a ∉ searchRegs, c₁.mem a = c.mem a) : r.readyToSearch c₁ := by
  obtain ⟨⟨hn, he, hp⟩, hr, hs, hd, hb, hnb⟩ := h
  have eqLow (a : ℕ) (ha : a < 31) := hm a (by simp only [searchRegs, Finset.mem_Ico]; omega)
  have eqHigh (a : ℕ) (ha : 56 ≤ a) := hm a (by simp only [searchRegs, Finset.mem_Ico]; omega)
  have he' : EliminationState x c₁ := by
    simp only [EliminationState, FirstSetupState] at he ⊢
    simpa only [eqLow Reg.maximumEntry (by decide), eqLow Reg.maxDiagonal (by decide),
      eqLow Reg.nonnegative (by decide), eqLow Reg.entryLimit (by decide),
      eqHigh Reg.gramBitCount (by decide), eqHigh Reg.coefficientBits (by decide),
      eqHigh Reg.positiveCap (by decide), eqHigh Reg.negativeCap (by decide),
      eqHigh Reg.gramCells (by decide), eqHigh Reg.pivotRowsBase (by decide),
      eqHigh Reg.firstTableBase (by decide), eqHigh Reg.secondTableBase (by decide),
      eqHigh Reg.termsBase (by decide), eqHigh Reg.coefficientsBase (by decide),
      eqHigh Reg.candidateBase (by decide), eqHigh Reg.fullStackBase (by decide)] using he
  obtain ⟨_, _, _, _, _, _, hrbase, _, _, _, hcbase, _, _⟩ := he
  refine ⟨⟨hn, he', ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · cases r with
    | full => trivial
    | pivot P =>
      obtain ⟨hP, hplan, hg⟩ := hp
      have hnPos : 0 ≤ 4 * (x.n : ℤ) * x.n := by positivity
      have htPos : 0 ≤ 4 * (x.t : ℤ) * x.t := by positivity
      have hrows : 56 ≤ (c.mem Reg.pivotRowsBase).toNat := by
        rw [hrbase]
        simp only [eliminationStart, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        omega
      have hcoeff : 56 ≤ (c.mem Reg.coefficientsBase).toNat := by
        rw [hcbase]
        simp only [eliminationStart, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        omega
      refine ⟨hP, ?_, ?_⟩
      · change PlanCells.Holds planCells P c.mem at hplan
        change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hplan
        simp only [PlanCells.Holds, planCells, eqHigh Reg.rank (by decide),
          eqHigh Reg.denominator (by decide), eqHigh Reg.pivotRowsBase (by decide),
          eqHigh Reg.coefficientsBase (by decide)]
        obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hplan
        refine ⟨h₁,h₂,h₃,h₄,fun a => ?_,fun i a => ?_⟩
        · rw [eqHigh _ (by omega)]
          exact h₅ a
        · rw [eqHigh _ (by omega)]
          exact h₆ i a
      · intro i j
        rw [eqHigh _ (by change 56 ≤ 128 + _ + _; omega)]
        exact hg i j
  · simpa only [eqLow Reg.searchRows (by decide)] using hr
  · simpa only [eqLow Reg.searchStride (by decide)] using hs
  · simpa only [eqLow Reg.searchMaxDiagonal (by decide)] using hd
  · simpa only [eqLow Reg.searchBound (by decide)] using hb
  · simpa only [eqLow Reg.negSearchBound (by decide)] using hnb

local syntax "root_fit" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| root_fit [$facts,*]) => `(tactic| fits [Reg.rowCells, Reg.stackBase, Reg.depth,
      Reg.rowBase, Reg.rowEnd, Reg.levelAddress, Reg.pivotMatrixBase, Reg.fullStackBase,
      Reg.searchRows, $facts,*])
  | `(tactic| root_fit) => `(tactic| root_fit [])

local syntax "root_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| root_norm [$facts,*]) => `(tactic| norm [Reg.rowCells, Reg.stackBase, Reg.depth,
      Reg.rowBase, Reg.rowEnd, Reg.levelAddress, Reg.pivotMatrixBase, Reg.fullStackBase,
      Reg.searchRows, $facts,*])
  | `(tactic| root_norm) => `(tactic| root_norm [])

private theorem root_body_start (hp : c.pc = r.bodyAt)
    (hsize : c.mem Reg.rowCells = 2 * x.n) (hbase : c.mem Reg.stackBase = r.stack)
    (hrows : c.mem Reg.searchRows = r.rows)
    (hpivot : match r with
      | .full => True
      | .pivot _ => c.mem Reg.pivotMatrixBase = pivotMatrixStart x.n) :
    Wp listingProgram x.input (2 ^ r.W - 1) searchRegs c fun k c' =>
      k ≤ 7 ∧ RootRegisters r c' ∧ c'.current = c.current ∧ c'.records = c.records ∧
        c'.pc = if r.rows = 0 then Code.Search.visitLeaf r.bodyAt
          else Code.Search.startScan r.bodyAt := by
  obtain ⟨hV, hrV, hnV, hsV, _, _⟩ := root_bounds r
  have hStack : 0 ≤ (r.stack : ℤ) := by positivity
  have hRows : 0 ≤ (r.rows : ℤ) := by positivity
  have hSize : 0 ≤ (x.n : ℤ) := by positivity
  have hleaf : Code.Search.visitLeaf r.bodyAt ≤ 1024 := by
    cases r
    · change Code.Search.visitLeaf (fullSearchAt + Code.Search.fullStart.length) ≤ 1024
      rw [fullSearchAt_eq]
      decide
    · change Code.Search.visitLeaf (pivotSearchAt + Code.Search.pivotStart.length) ≤ 1024
      rw [pivotSearchAt_eq]
      decide
  have hscan : Code.Search.startScan r.bodyAt ≤ 1024 := by
    cases r
    · change Code.Search.startScan (fullSearchAt + Code.Search.fullStart.length) ≤ 1024
      rw [fullSearchAt_eq]
      decide
    · change Code.Search.startScan (pivotSearchAt + Code.Search.pivotStart.length) ≤ 1024
      rw [pivotSearchAt_eq]
      decide
  obtain ⟨pc, mem, written, records, current⟩ := c
  change pc = r.bodyAt at hp
  subst pc
  dsimp only at hsize hbase hrows hpivot
  refine Wp.assign (x := Reg.depth) (y := lit 0)
    (by simpa using body_fetch r (j := 0) (by decide) (by cases r <;> rfl))
    (by root_fit) (by decide) ?_
  root_norm
  refine Wp.assign (x := Reg.rowBase) (y := reg Reg.stackBase)
    (body_fetch r (j := 1) (by decide) (by cases r <;> rfl))
    (by root_fit [hbase]) (by decide) ?_
  root_norm [hbase]
  refine Wp.compute (o := .add) (x := Reg.rowEnd) (y := reg Reg.rowBase) (z := reg Reg.rowCells)
    (by simp only [Nat.add_assoc]; exact body_fetch r (j := 2) (by decide) (by cases r <;> rfl))
    rfl (by root_fit [hsize]) (by decide) ?_
  root_norm [hsize]
  refine Wp.compute (o := .sub) (x := Reg.rowEnd) (y := reg Reg.rowEnd) (z := lit 2)
    (by simp only [Nat.add_assoc]; exact body_fetch r (j := 3) (by decide) (by cases r <;> rfl))
    rfl (by root_fit) (by decide) ?_
  root_norm
  refine Wp.compute (o := .sub) (x := Reg.levelAddress) (y := reg Reg.stackBase) (z := lit 2)
    (by simp only [Nat.add_assoc]; exact body_fetch r (j := 4) (by decide) (by cases r <;> rfl))
    rfl (by root_fit [hbase]) (by decide) ?_
  root_norm [hbase]
  by_cases hz : r.rows = 0
  case' pos =>
    refine Wp.jumpIf_pos (ρ := .eq) (y := reg Reg.depth) (z := reg Reg.searchRows)
      (ℓ := Code.Search.visitLeaf r.bodyAt)
      (by simp only [Nat.add_assoc]; exact body_fetch r (j := 5) (by decide) (by cases r <;> rfl))
      ?_ (by root_fit [hrows]) ?_
    simp [Comparison.holds, Reg.depth, Reg.searchRows, hrows, hz]
  case' neg =>
    refine Wp.jumpIf_neg (ρ := .eq) (y := reg Reg.depth) (z := reg Reg.searchRows)
      (ℓ := Code.Search.visitLeaf r.bodyAt)
      (by simp only [Nat.add_assoc]; exact body_fetch r (j := 5) (by decide) (by cases r <;> rfl))
      ?_ (by root_fit [hrows]) ?_
    · simp [Comparison.holds, Reg.depth, Reg.searchRows, hrows]
      omega
    refine Wp.jump (ℓ := Code.Search.startScan r.bodyAt)
      (by simp only [Nat.add_assoc]; exact body_fetch r (j := 6) (by decide) (by cases r <;> rfl))
      (by omega) ?_
  all_goals
    apply Wp.done
    cases r <;> simp_all [RootRegisters, Reg.rowCells, Reg.stackBase, Reg.depth, Reg.rowBase,
      Reg.rowEnd, Reg.levelAddress, Reg.pivotMatrixBase]

theorem root_start_wp (hp : c.pc = r.searchAt) (h : r.readyToSearch c) :
    Wp listingProgram x.input (2 ^ r.W - 1) searchRegs c fun k c' =>
      k ≤ 12 ∧ RootRegisters r c' ∧ c'.current = c.current ∧ c'.records = c.records ∧
        c'.pc = if r.rows = 0 then Code.Search.visitLeaf r.bodyAt
          else Code.Search.startScan r.bodyAt := by
  have hrows := h.2.1
  have hbase : c.mem Reg.fullStackBase = fullStackStart x.t x.n := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbase⟩ := h.1.2.1
    exact hbase
  have ⟨hV, hrV, hnV, hsV, hqV, hnnV⟩ := root_bounds r
  obtain ⟨pc, mem, written, records, current⟩ := c
  change pc = r.searchAt at hp
  subst pc
  have hn : x.input 1 = x.n := rfl
  cases r with
  | full =>
    have hstack : mem Reg.fullStackBase = (fullStackStart x.t x.n : ℤ) := hbase
    simp only [Route.rows, Route.stack] at hrV hsV hrows
    have hnZ : 0 ≤ (x.n : ℤ) := by positivity
    have htZ : 0 ≤ (x.t : ℤ) := by positivity
    have hstackZ : 0 ≤ (fullStackStart x.t x.n : ℤ) := by positivity
    refine Wp.compute (o := .add) (x := Reg.rowCells) (y := inp 1) (z := inp 1)
      (by simpa [Route.searchAt] using fullSearch_placed.fetch (i := 0) rfl) rfl ?_ (by decide) ?_
    · root_fit [hn]
    root_norm [hn]
    refine Wp.compute (o := .add) (x := Reg.stackBase) (y := reg Reg.fullStackBase) (z := lit 2)
      (by dsimp only [Route.searchAt]; exact fullSearch_placed.fetch (i := 1) rfl) rfl ?_
      (by decide) ?_
    · root_fit [hstack]
    root_norm [hstack]
    refine Wp.mono (root_body_start (r := Route.full)
      (by dsimp only [Route.searchAt, Route.bodyAt]; rw [Nat.add_assoc fullSearchAt]; congr 1)
      ?_ ?_ ?_ trivial) ?_
    · root_norm; ring
    · root_norm [Route.stack, fullStackStart]
      simp
    · root_norm [Route.rows, hrows]
    · rintro k c' ⟨hk, hs, hc, hr, hp⟩
      exact ⟨by omega, hs, hc, hr, hp⟩
  | pivot P =>
    have hnZ : 0 ≤ (x.n : ℤ) := by positivity
    have hnnZ : 0 ≤ (x.n : ℤ) * x.n := by positivity
    have hpZ : 0 ≤ (P.r : ℤ) := by positivity
    have hs : (x.n : ℤ) * x.n = ((x.n * x.n : ℕ) : ℤ) := by simp
    simp only [Route.rows, Route.stack, pivotStackStart, Nat.mul_assoc] at hrV hsV hrows
    simp only [pivotMatrixStart, pivotGramBase] at hqV
    refine Wp.compute (o := .add) (x := Reg.rowCells) (y := inp 1) (z := inp 1)
      (by simpa [Route.searchAt] using pivotSearch_placed.fetch (i := 0) rfl) rfl ?_ (by decide) ?_
    · root_fit [hn]
    root_norm [hn]
    refine Wp.compute (o := .mul) (x := Reg.stackBase) (y := inp 1) (z := inp 1)
      (by dsimp only [Route.searchAt]; exact pivotSearch_placed.fetch (i := 1) rfl) rfl ?_
      (by decide) ?_
    · root_fit [hn, hs]
    root_norm [hn, hs]
    refine Wp.compute (o := .add) (x := Reg.pivotMatrixBase) (y := reg Reg.stackBase)
      (z := lit pivotGramBase)
      (by dsimp only [Route.searchAt]; repeat rw [Nat.add_assoc pivotSearchAt]
          exact pivotSearch_placed.fetch rfl) rfl ?_ (by decide) ?_
    · root_fit [pivotGramBase]
    root_norm [pivotGramBase]
    refine Wp.compute (o := .add) (x := Reg.stackBase) (y := reg Reg.stackBase)
      (z := reg Reg.stackBase)
      (by dsimp only [Route.searchAt]; repeat rw [Nat.add_assoc pivotSearchAt]
          exact pivotSearch_placed.fetch rfl) rfl ?_ (by decide) ?_
    · root_fit
    root_norm
    refine Wp.compute (o := .add) (x := Reg.stackBase) (y := reg Reg.stackBase) (z := lit 130)
      (by dsimp only [Route.searchAt]; repeat rw [Nat.add_assoc pivotSearchAt]
          exact pivotSearch_placed.fetch rfl) rfl ?_ (by decide) ?_
    · root_fit
    root_norm
    refine Wp.mono (root_body_start (r := .pivot P)
      (by dsimp only [Route.searchAt, Route.bodyAt]
          repeat rw [Nat.add_assoc pivotSearchAt]
          congr 1)
      ?_ ?_ ?_ ?_) ?_
    · root_norm; ring
    · root_norm [Route.stack, pivotStackStart]; push_cast; ring
    · root_norm [Route.rows, hrows]
    · root_norm [pivotMatrixStart, pivotGramBase, hs]; push_cast; ring
    · rintro k c' ⟨hk, hs, hc, hr, hp⟩
      exact ⟨by omega, hs, hc, hr, hp⟩

theorem root_pass (h : r.readyToSearch c) :
    prefixTestPasses r.E x.n x.D r.gram [] = true := by
  rw [prefixTestPasses_eq]
  apply decide_eq_true
  have hd := (nonnegative_iff x.G).mp h.1.1
  have hg (i : Fin r.rows) : 0 ≤ r.gram i i := by
    cases r with
    | full => exact hd i
    | pivot P => exact hd (P.row i)
  unfold valid
  simp [hg]

theorem root_start_state (h : r.readyToSearch c) (hc : c.current = [])
    (hs : RootRegisters r c₁) (hc' : c₁.current = c.current)
    (hm : Agrees searchRegs (2 ^ r.W - 1) c c₁) : SearchState r [] c₁ := by
  obtain ⟨hn, hf, hd, hb, he, hl, hq⟩ := hs
  refine ⟨readySearch_keep h (fun a ha => ?_), hc'.trans hc, by simp, by simp,
    hn, hf, hd, by simpa using hb, by simpa using he, by simpa using hl, hq, by simp⟩
  rcases hm a with h | ⟨h, -⟩
  · exact h.1
  · exact (ha h).elim

theorem root_return_wp (hpc : c.pc = Code.Search.returnToParent r.bodyAt)
    (hf : SearchState r [] c) :
    Wp listingProgram x.input (2 ^ r.W - 1) searchRegs c fun k c' =>
      k ≤ 1 ∧ listingProgram[c'.pc]? = some .halt ∧
        c'.current = [] ∧ c'.records = c.records := by
  have hd : c.mem Reg.depth = 0 := hf.2.2.2.2.2.2.1
  have hc := hf.2.1
  have hV := (root_bounds r).1
  have hhalt : Code.Search.halt r.bodyAt ≤ 1024 := by
    cases r
    · change Code.Search.halt (fullSearchAt + Code.Search.fullStart.length) ≤ 1024
      rw [fullSearchAt_eq]; decide
    · change Code.Search.halt (pivotSearchAt + Code.Search.pivotStart.length) ≤ 1024
      rw [pivotSearchAt_eq]; decide
  cases r <;>
    refine Wp.jumpIf_pos
      (by rw [hpc]; exact body_fetch _ (j := 71) (by decide) rfl)
      (by simp [Comparison.holds, hd]) ?_ ?_ <;>
    first
    | exact Wp.done ⟨by decide, body_fetch _ (j := 77) (by decide) rfl, hc, rfl⟩
    | change InRange _ [(Reg.depth : ℤ), c.mem Reg.depth, 0, (Code.Search.halt _ : ℤ)]
      simp only [hd, inRange_cons, inRange_nil, and_true]
      have hdepth : (Reg.depth : ℤ) = 33 := rfl
      rw [hdepth]
      omega

private theorem searchRegisters_run {k N : ℕ}
    (h : Runs listingProgram x.input (2 ^ r.W - 1) searchRegs c k c₁)
    (hk : k ≤ N) (hq : Q c₁) :
    SearchSegment r p L c (N * (r.W + 1)^2)
      (space x.input x.size c + searchRegs.card * (bits (2 ^ r.W - 1 : ℕ) + 1)) Q := by
  have hb : bits (2 ^ r.W - 1 : ℕ) ≤ r.W := by
    change (2 ^ r.W - 1).size ≤ r.W
    apply Nat.size_le.mpr
    have hpos : 0 < 2 ^ r.W := by positivity
    omega
  have hw := h.within (size := x.size) (I := x.input) (S :=
    space x.input x.size c + searchRegs.card * (bits (2 ^ r.W - 1 : ℕ) + 1)) le_rfl
  have ht := Nat.mul_le_mul hk (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 2)
  exact ⟨k, c₁, ⟨hw.reach, hw.defined, hw.time_le.trans ht, hw.space_le⟩,
    fun j hj => (h.agrees j hj).searchRegisters (fun _ ha => ha), hq, fun _ _ => trivial⟩

/-- The empty prefix enters the leaf or row scan, then returns to the halting instruction. -/
theorem searchRoot : SearchRootContract := by
  intro scan leaf output trees x r c hp hready hc hr hs
  let z := r.meter r.rows []
  let K := (r.W + 1)^2
  let C := charge r.rows x.n x.D []
  let B := if r.rows = 0 then outputWork 0 r.rows x.n else z.spent - C
  let S := r.baseSpace + (r.W + 1) * (10 + z.high) + z.outputState.high
  let records := (z.outputState.outputState.map rowMajor).reverse
  let post (c' : Config) := listingProgram[c'.pc]? = some .halt ∧ c'.current = [] ∧
    c'.records = records
  have hpass := root_pass hready
  have hspace (c' : Config) (h : SearchWrites r [] z.outputState.high c c') :
      space x.input x.size c' ≤ S := by
    apply (h.space_le (meter_leaf_space r r.rows [])).trans
    dsimp only [S]
    have hcard := (stackWords_cells r []).trans (meter_high r r.rows [])
    exact Nat.add_le_add_right (Nat.add_le_add hs
      (Nat.mul_le_mul_left _ (hcard.trans (Nat.le_add_left _ _)))) _
  have start : SearchSegment r [] z.outputState.high c (12 * K) S
      (fun c' => SearchState r [] c' ∧ c'.records = [] ∧
        c'.pc = if r.rows = 0 then Code.Search.visitLeaf r.bodyAt
          else Code.Search.startScan r.bodyAt) := by
    obtain ⟨k, c', run, hk, hregs, hcurrent, hrecords, hpc'⟩ := root_start_wp hp hready
    have hkeep := root_start_state hready hc hregs hcurrent (run.iterate ▸ run.agrees k le_rfl)
    exact (searchRegisters_run (r := r) run hk
      (Q := fun c' => SearchState r [] c' ∧ c'.records = [] ∧
        c'.pc = if r.rows = 0 then Code.Search.visitLeaf r.bodyAt
          else Code.Search.startScan r.bodyAt) ⟨hkeep, hrecords.trans hr, hpc'⟩).rebound
      le_rfl le_rfl hspace (fun _ h => h)
  have body (c' : Config) (hf : SearchState r [] c')
      (hpc : c'.pc = if r.rows = 0 then Code.Search.visitLeaf r.bodyAt
          else Code.Search.startScan r.bodyAt) :
      ∃ S', SearchSegment r [] z.outputState.high c' (K * B + z.outputState.spent) S'
        (Returns r [] c' records) := by
    cases hm : r.rows with
    | zero =>
      have hp' := hpc.trans (ite_eq_left hm)
      have hlen : ([] : List ℕ).length = r.rows := hm.symm
      dsimp only [B, z, records]
      rw [hm, ite_eq_left (rfl : (0 : ℕ) = 0)]
      have h := visitLeaf_run leaf output hp' hf hlen hpass
      dsimp only at h
      rw [hm] at h
      exact ⟨_, h.mapGuard (fun _ _ => trivial)⟩
    | succ d =>
      have hn : r.rows ≠ 0 := by omega
      have hp' := hpc.trans (ite_eq_right hn)
      have hlen : ([] : List ℕ).length + (d + 1) = r.rows := by simpa using hm.symm
      dsimp only [B, z, records]
      rw [ite_eq_right hn, hm]
      exact ⟨_, (scan d (trees d) x r [] c' hp' hf hpass hlen).mapGuard (fun _ _ => trivial)⟩
  have middle := start.follow (Q' := Returns r [] c records) (T' := K * B + z.outputState.spent)
    (fun c' ⟨hf, hrec, hp'⟩ => by
      obtain ⟨S', h⟩ := body c' hf hp'
      exact ⟨S', h.mapPost (fun c'' ⟨hpc, hf', hk', hrec'⟩ => ⟨hpc, hf', by simp [KeepsPrefix],
        hrec'.trans (by rw [hrec, hr])⟩)⟩) hspace
  have run := middle.follow (Q' := post) (T' := K)
    (fun c' ⟨hp', hf', _, hrec⟩ => by
      obtain ⟨k, c'', hrun, hk, hhalt, hcur, hrec'⟩ := root_return_wp hp' hf'
      have hout : post c'' :=
        ⟨hhalt, hcur, hrec'.trans (hrec.trans (by simp [hr]))⟩
      exact ⟨_, by simpa only [Nat.one_mul] using searchRegisters_run hrun hk hout⟩) hspace
  let T := 12 * K + (K * B + z.outputState.spent) + K
  refine ⟨T, ?_, ?_⟩
  · have hcharged : C ≤ z.spent := meter_charge r r.rows []
    have hroot : 14 + B ≤ z.spent := by
      by_cases h : r.rows = 0
      · dsimp only [B]
        rw [ite_eq_left h]
        exact (show 14 + outputWork 0 r.rows x.n ≤ C by unfold C charge; simp; omega).trans hcharged
      · have hC : 14 ≤ C := (by omega : 14 ≤ 19 + 4 * (r.rows * x.n)).trans (charge_lower r [])
        dsimp only [B]
        rw [ite_eq_right h]
        omega
    -- Twelve startup instructions and the return leave one bit operation for halt.
    have hK : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    have htime := Nat.mul_le_mul_left K hroot
    rw [Nat.mul_add] at htime
    change T + 1 ≤ K * z.spent + z.outputState.spent
    dsimp only [T]
    have h14 : K * 14 = 12 * K + K + K := by omega
    omega
  · obtain ⟨k, c', hrun, _, hpost, _⟩ := run
    exact ⟨k, c', hrun, hpost⟩

end HadamardCount.Listing.Machine
