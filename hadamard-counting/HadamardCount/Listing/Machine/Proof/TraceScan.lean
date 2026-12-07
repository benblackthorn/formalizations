/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Proof.RowScanProof
import HadamardCount.Listing.Machine.Scan
import HadamardCount.Listing.Machine.Tactic

/-!
# The direct child entries of the row scan

A local run stays between child calls. A child call records the row on the stack when
control enters the node test.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Search Reg Instructions RowScan InlinedScan
open scoped BigOperators Function

namespace ScanTrace

/-- Possible successor addresses, before reading a branch condition. -/
@[expose] def successors (pc : ℕ) : List ℕ :=
  match listingProgram[pc]? with
  | some (.jump dst) => [dst]
  | some (.jumpIf _ _ _ dst) => [dst, pc + 1]
  | some .halt | none => []
  | some _ => [pc + 1]

theorem successor_of_step {I : ℕ → ℤ} {c c' : Config}
    (h : step listingProgram I c = some c') :
    c'.pc ∈ successors c.pc := by
  unfold step at h
  unfold successors
  cases he : listingProgram[c.pc]? with
  | none => simp [he] at h
  | some i =>
    rw [he] at h
    cases i <;> simp only [Instruction.exec] at h
    case jumpIf cmp y z dst =>
      cases h
      by_cases hb : cmp.holds (y.val I c.mem) (z.val I c.mem) <;> simp [hb]
    all_goals
      first
      | contradiction
      | cases h; simp
      | split at h <;> (first | contradiction | cases h; simp)
      | rename_i op dst a b
        cases ha : op.apply (a.val I c.mem) (b.val I c.mem) <;> simp [ha] at h
        cases h
        simp

private abbrev TraceFor {x : Instance} (r : Route x) (p : List ℕ) :=
  ListingScanTrace x.input r.bodyAt x.n (rowStart r p) p.length (ChildEntry r p)

/-- Control-flow shape of a single machine instruction. -/
inductive Flow where
  | halt | next | jump (dst : ℕ) | branch (dst : ℕ)

/-- Extract the control-flow shape of an instruction. -/
@[expose] def flowOf : Instruction → Flow
  | .jump dst => .jump dst
  | .jumpIf _ _ _ dst => .branch dst
  | .halt => .halt
  | _ => .next

private def shiftFlow (b : ℕ) : Flow → Flow
  | .halt => .halt
  | .next => .next
  | .jump d => .jump (b + d)
  | .branch d => .branch (b + d)

/-- Successor addresses determined by a control-flow shape at `pc`. -/
@[expose] def flowSucc (pc : ℕ) : Flow → List ℕ
  | .halt => []
  | .next => [pc + 1]
  | .jump d => [d]
  | .branch d => [d, pc + 1]

private theorem flowSucc_shift (b j : ℕ) (f : Flow) :
    flowSucc (b + j) (shiftFlow b f) = (flowSucc j f).map (b + ·) := by
  cases f <;> simp [flowSucc, shiftFlow, Nat.add_assoc]

/-- Relative control-flow shapes of the shared search body. -/
@[expose] def bodyFlows : List Flow :=
  (Code.Search.searchBody 0 4 .loadInput).map flowOf

/-- Relative successor offsets within the search body. -/
@[expose] def bodyStep (j : ℕ) : List ℕ :=
  match bodyFlows[j]? with
  | some f => flowSucc j f
  | none => []

private theorem searchBody_flow_full (b : ℕ) :
    (Code.Search.searchBody b 4 .loadInput).map flowOf = bodyFlows.map (shiftFlow b) := by
  simp only [bodyFlows, Code.Search.searchBody, List.map_cons, List.map_nil, flowOf, shiftFlow,
    testNode, testLetter, startPairs, testPair, dotCoordinate, comparePair, testedNode,
    startScan, tryCoordinate, scanLeaf, enterChild, nextTrial, scanEmptyRow,
    returnToParent, halt, visitLeaf, zero_add]

private theorem searchBody_flow_pivot (b : ℕ) :
    (Code.Search.searchBody b pivotGramBase .load).map flowOf =
      bodyFlows.map (shiftFlow b) := by
  simp only [bodyFlows, Code.Search.searchBody, List.map_cons, List.map_nil, flowOf, shiftFlow,
    testNode, testLetter, startPairs, testPair, dotCoordinate, comparePair, testedNode,
    startScan, tryCoordinate, scanLeaf, enterChild, nextTrial, scanEmptyRow,
    returnToParent, halt, visitLeaf, zero_add]

private theorem body_succ_eq {x : Instance} (r : Route x) (j : ℕ) (hj : j < 78) :
    successors (r.bodyAt + j) = (bodyStep j).map (r.bodyAt + ·) := by
  have hs (pc : ℕ) :
      successors pc = match (listingProgram[pc]?).map flowOf with
        | some f => flowSucc pc f
        | none => [] := by
    unfold successors
    cases listingProgram[pc]? with
    | none => rfl
    | some ins => cases ins <;> rfl
  have hfetch : (listingProgram[r.bodyAt + j]?).map flowOf =
      (bodyFlows[j]?).map (shiftFlow r.bodyAt) := by
    cases r with
    | full =>
      have he := fullSearch_placed (Code.Search.fullStart.length + j) (by change 2 + j < 95; omega)
      rw [← Nat.add_assoc] at he
      change (listingProgram[fullSearchAt + Code.Search.fullStart.length + j]?).map flowOf = _
      rw [he]
      change ((Code.Search.fullStart ++ Code.Search.searchBody _ 4 .loadInput ++ _)[
        Code.Search.fullStart.length + j]?).map flowOf = _
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by change j < 78; exact hj), ← List.getElem?_map,
        searchBody_flow_full, List.getElem?_map]
      rfl
    | pivot P =>
      have he := pivotSearch_placed (Code.Search.pivotStart.length + j)
        (by change 5 + j < 99; omega)
      rw [← Nat.add_assoc] at he
      change (listingProgram[pivotSearchAt + Code.Search.pivotStart.length + j]?).map flowOf = _
      rw [he]
      change ((Code.Search.pivotStart ++ Code.Search.searchBody _ pivotGramBase .load ++ _)[
        Code.Search.pivotStart.length + j]?).map flowOf = _
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by change j < 78; exact hj), ← List.getElem?_map,
        searchBody_flow_pivot, List.getElem?_map]
      rfl
  rw [hs, hfetch]
  unfold bodyStep
  cases bodyFlows[j]? with
  | none => rfl
  | some f => exact flowSucc_shift r.bodyAt j f

/-- Check that no path of length `k` inside the search body starting at `u` visits `m₁` or `m₂`
and ends at `target`. Returns `false` if any reachable state leaves the search body. -/
@[expose] def bodyAvoids (m₁ m₂ target : ℕ) : ℕ → ℕ → Bool → Bool
  | 0, u, marked => !marked || u != target
  | k + 1, u, marked =>
    decide (u < 78) && (bodyStep u).all fun dst =>
      bodyAvoids m₁ m₂ target k dst (marked || u == m₁ || u == m₂)

theorem bodyAvoids_sound {x : Instance} {r : Route x} {I : ℕ → ℤ} {c c' : Config}
    {m₁ m₂ target k u : ℕ} {marked : Bool}
    (hr : ListingSteps I c k c') (hu : c.pc = r.bodyAt + u) (ht : c'.pc = r.bodyAt + target)
    (hsafe : bodyAvoids m₁ m₂ target k u marked = true) :
    ¬ (marked = true ∨ ∃ j < k, let q := (next listingProgram I)^[j] c
      q.pc = r.bodyAt + m₁ ∨ q.pc = r.bodyAt + m₂) := by
  induction k generalizing c u marked with
  | zero =>
    rcases hr with ⟨rfl, _⟩
    dsimp only [Function.iterate_zero_apply] at ht
    have hut : u = target := by omega
    subst hut
    simp only [bodyAvoids, bne_self_eq_false, Bool.or_false, Bool.not_eq_true'] at hsafe
    rintro (h | ⟨j, hj, _⟩)
    · rw [hsafe] at h; contradiction
    · omega
  | succ k ih =>
    simp only [bodyAvoids, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsafe
    obtain ⟨hu78, hall⟩ := hsafe
    have he : step listingProgram I c ≠ none := hr.2 0 (by omega)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp he
    have hnext := next_of_step hz
    have hsucc : z.pc ∈ (bodyStep u).map (r.bodyAt + ·) := by
      rw [← body_succ_eq r u hu78, ← hu]
      exact successor_of_step hz
    obtain ⟨dst, hdst, hzp⟩ := List.mem_map.mp hsucc
    have hi (j : ℕ) : (next listingProgram I)^[j + 1] c = (next listingProgram I)^[j] z := by
      rw [Function.iterate_succ_apply, hnext]
    have hr' : ListingSteps I z k c' := ⟨(hi k).symm.trans hr.1, fun j hj => by
      rw [← hi]; exact hr.2 _ (by omega)⟩
    have hih := ih hr' hzp.symm (hall dst hdst)
    rintro (hm | ⟨j, hj, hq⟩)
    · exact hih (Or.inl (by simp [hm]))
    · cases j with
      | zero =>
        change c.pc = r.bodyAt + m₁ ∨ c.pc = r.bodyAt + m₂ at hq
        have hmu : u = m₁ ∨ u = m₂ := by omega
        exact hih (Or.inl (by rcases hmu with rfl | rfl <;> simp))
      | succ j =>
        exact hih (Or.inr ⟨j, by omega, by simpa only [hi] using hq⟩)

private theorem trace_local {x : Instance} {r : Route x} {p : List ℕ}
    {c c' : Config} {k V a b K lo hi : ℕ}
    (h : Runs listingProgram x.input V (localCells lo hi false) c k c')
    (baseLo : r.stack ≤ lo) (hp : c.pc = r.bodyAt + a) (hp' : c'.pc = r.bodyAt + b) (hk : k ≤ K)
    (safe : ∀ j : Fin (K + 1), bodyAvoids 58 71 b j a false = true) :
    TraceFor r p c k [] c' := by
  refine .localRun ⟨h.iterate, h.defined⟩ ?_ ?_
  · intro j hj
    have hnot := bodyAvoids_sound (r := r) ⟨h.iterate, h.defined⟩ hp hp' (safe ⟨k, by omega⟩)
    exact ⟨fun he => hnot (Or.inr ⟨j, hj, Or.inl he⟩),
      fun he => hnot (Or.inr ⟨j, hj, Or.inr he⟩)⟩
  · intro j hj
    have hn : depth ∉ localCells lo hi false := by
      have hlow := stack_lo r
      simp [localCells, depth, rowBase, rowEnd, levelAddress, trial, targetOffset,
        remainingNorm, trialSquare, Finset.mem_Ico]
      omega
    exact ((h.agrees j hj depth).resolve_right (fun h => hn h.1)).1

private theorem trace_append {x : Instance} {r : Route x} {p : List ℕ}
    {c a c' : Config} {k l : ℕ} {u v : List (Fin x.n → ℤ)}
    (h : TraceFor r p c k u a) (h' : TraceFor r p a l v c') :
    TraceFor r p c (k + l) (u ++ v) c' :=
  .append h h'

private theorem trace_before_return {I : ℕ → ℤ} {body n base depth : ℕ}
    {entered : (Fin n → ℤ) → Config → Prop} {c c' : Config} {k : ℕ} {rows : List (Fin n → ℤ)}
    (h : ListingScanTrace I body n base depth entered c k rows c') (hd : c.mem Reg.depth = depth) :
    ListingSteps I c k c' ∧ c'.mem Reg.depth = depth ∧
      ∀ j < k, BeforeSearchReturn body depth ((next listingProgram I)^[j] c) := by
  have join {a b z : Config} {k l : ℕ} {P : Config → Prop}
      (hk : ListingSteps I a k b) (hl : ListingSteps I b l z)
      (h₁ : ∀ j < k, P ((next listingProgram I)^[j] a))
      (h₂ : ∀ j < l, P ((next listingProgram I)^[j] b)) :
      ListingSteps I a (k + l) z ∧ ∀ j < k + l, P ((next listingProgram I)^[j] a) := by
    refine ⟨⟨by rw [iterate_shift, hk.1, hl.1], ?_⟩, ?_⟩
    · intro j hj
      by_cases h : j < k
      · exact hk.2 j h
      · obtain ⟨u, rfl⟩ : ∃ u, j = k + u := ⟨j - k, by omega⟩
        rw [iterate_shift, hk.1]
        exact hl.2 u (by omega)
    · intro j hj
      by_cases h : j < k
      · exact h₁ j h
      · obtain ⟨u, rfl⟩ : ∃ u, j = k + u := ⟨j - k, by omega⟩
        rw [iterate_shift, hk.1]
        exact h₂ u (by omega)
  induction h with
  | localRun hs hpc hmem =>
    exact ⟨hs, hs.1 ▸ (hmem _ le_rfl).trans hd, fun j hj =>
      ⟨le_of_eq ((hmem j hj.le).trans hd).symm, fun he => ((hpc j hj).2 he).elim⟩⟩
  | child _ _ hpush hpushSafe _ _ _ hbody hbodySafe _ _ hpop hpopSafe _ hdepth _ =>
    obtain ⟨hs, hsafe⟩ := join hpush hbody (fun j hj => (hpushSafe j hj).1) fun j hj => by
      have hh := hbodySafe j hj
      exact ⟨by have := hh.1; push_cast at *; omega, fun _ => by
        have := hh.1; push_cast at *; omega⟩
    obtain ⟨hr, hguard⟩ := join hs hpop hsafe (fun j hj => (hpopSafe j hj).1)
    exact ⟨hr, hdepth, hguard⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨hk, hkdepth, h₁⟩ := ih₁ hd
    obtain ⟨hl, hldepth, h₂⟩ := ih₂ hkdepth
    obtain ⟨hr, hguard⟩ := join hk hl h₁ h₂
    exact ⟨hr, hldepth, hguard⟩

private def scanRows (E n k w : ℕ) (q : ℤ) : List (Fin n → ℤ) :=
  (HadamardCount.Listing.Search.scanRow E (fun z acc => decodeRow E n z :: acc) k w q
    []).outputState.reverse

private def digitRows (E n k w : ℕ) (q v : ℤ) : List (Fin n → ℤ) :=
  if v * v ≤ q then scanRows E n k (w * radix E + partDigit E (Part.ofInt v)) (q - v * v) else []

private theorem scanRows_succ {E n k w : ℕ} {q : ℤ} (hq : 0 ≤ q) :
    scanRows E n (k + 1) w q = (Scan.values E).flatMap (digitRows E n k w q) := by
  let emit (z : ℕ) (acc : List (Fin n → ℤ)) := decodeRow E n z :: acc
  have affine (j a : ℕ) (z : ℤ) (s : List (Fin n → ℤ)) :
      (HadamardCount.Listing.Search.scanRow E emit j a z s).outputState =
        (HadamardCount.Listing.Search.scanRow E emit j a z []).outputState ++ s := by
    have h := scanRow_map_all E (· ++ s) emit emit (fun _ _ => rfl) j a z []
    exact congrArg RowScan.Charges.outputState h
  have hneg : ¬ q < 0 := by omega
  unfold scanRows
  simp only [HadamardCount.Listing.Search.scanRow, hneg, ↓reduceIte, Scan.parts_eq_foldl,
    Part.value_ofInt]
  let start : RowScan.Charges (List (Fin n → ℤ)) := ⟨[], 6, 20⟩
  let f (a : RowScan.Charges (List (Fin n → ℤ))) (v : ℤ) :
      RowScan.Charges (List (Fin n → ℤ)) :=
    if v ^ 2 ≤ q then
      let z := HadamardCount.Listing.Search.scanRow E emit k
        (w * radix E + partDigit E (Part.ofInt v)) (q - v ^ 2) a.outputState
      ⟨z.outputState, a.ops + 24 + z.ops, max a.peak (20 + z.peak)⟩
    else ⟨a.outputState, a.ops + 24, a.peak⟩
  have step (a : RowScan.Charges (List (Fin n → ℤ))) (v : ℤ) :
      (f a v).outputState.reverse = a.outputState.reverse ++ digitRows E n k w q v := by
    simp only [f, digitRows, pow_two]
    split
    · rw [affine, List.reverse_append]
      rfl
    · simp
  have fold (vs : List ℤ) (a : RowScan.Charges (List (Fin n → ℤ))) :
      (vs.foldl f a).outputState.reverse =
        a.outputState.reverse ++ vs.flatMap (digitRows E n k w q) := by
    induction vs generalizing a with
    | nil => simp
    | cons v vs ih => simp only [List.foldl_cons, ih, step, List.flatMap_cons, List.append_assoc]
  exact fold (Scan.values E) start

local syntax "scan_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| scan_norm [$ts,*]) => `(tactic| norm [depth, rowBase, rowEnd,
      levelAddress, trial, targetOffset, remainingNorm, trialSquare, Reg.rowCells,
      searchBound, negSearchBound, Reg.searchStride, $ts,*])
  | `(tactic| scan_norm) => `(tactic| scan_norm [])

local syntax "scan_controls" : tactic
local macro_rules
  | `(tactic| scan_controls) => `(tactic|
      rintro a (ha | ha | ha | ha | ha | ⟨ha, _⟩) <;> subst a <;>
      norm [rowCells, stackBase, depth, rowBase, rowEnd, pivotMatrixBase,
        trial, trialSquare, remainingNorm, targetOffset, levelAddress])

private theorem trace_child_round_trip {x : Instance} {r : Route x} {p : List ℕ} {d w : ℕ}
    {c : Config} (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true)
    (hc : ParentAt r p ((level (rowStart r p) x.n : ℤ) - 2) c)
    (hpc : c.pc = enterChild r.bodyAt) (hw : w < radix r.E ^ x.n)
    (hnorm : HadamardCount.Listing.Search.rowNormSq r.E x.n w =
      HadamardCount.Listing.Search.nextTarget r.gram p)
    (digits : Digits (rowStart r p) r.E x.n w c) :
    ∃ steps c', InlinedScan.Outcome r (level (rowStart r p) x.n) 10 (child r p d w) c c' steps ∧
      ParentAt r p ((level (rowStart r p) x.n : ℤ) - 2) c' ∧
      c'.pc = (if x.n = 0 then returnToParent r.bodyAt else nextTrial r.bodyAt) ∧
      TraceFor r p c steps [decodeRow r.E x.n w] c' := by
  let b := rowStart r p
  let e := level b x.n
  have hb₀ : r.stack ≤ b := by dsimp [b, rowStart]; omega
  have hb₁ : 128 ≤ b := (stack_lo r).trans hb₀
  have hstep : p.length < r.rows := by omega
  have hb := slot_le r hstep
  have he := active_stack (r := r) hstep (j := x.n) le_rfl
  have hb' : b ≤ r.stack + 2 * (r.rows * x.n) :=
    (active_stack (r := r) hstep (j := 0) (Nat.zero_le _))
  have hend : rowStart r (w :: p) = e := end_of_row r p w
  have he' : (e : ℤ) = (b : ℤ) + 2 * x.n := by simp [e, level]
  obtain ⟨k₁, a, ha, hk₁, hpa, hpushSafe⟩ :=
    push_row r b p.length c hb₁ hb (depth_fits hstep) hpc hc.depthValue hc.row hc.last hc.cells
  have hA : InlinedScan.Outcome r e 4 (zeroTree x) c a k₁ := by
    exact InlinedScan.Outcome.localRun ha hb₀ (Or.inl le_rfl) hb' hk₁.le (by rw [hpa]; rfl)
  have hWa := hA.1.keep
  have hReady := hWa.ready hc.ready
  have hPa := hWa.prefix hc.ready hc.bounds (show b ≤ e by dsimp [e, level]; omega)
  have hDa := digits.keep hWa hc.ready hstep le_rfl le_rfl
  have hfa : SearchState r (w :: p) a := by
    apply ParentAt.to_searchState
    refine ⟨hReady, by rw [hpa]; exact hc.current, by simp; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact hc.codes u hu
    · rw [hpa]; exact hc.cells
    · rw [hpa]; exact hc.base
    · rw [hpa]; rfl
    · rw [hpa, hend, he']; push_cast; rfl
    · rw [hpa, hend, he']; scan_norm; ring
    · rw [hpa, hend]; exact hc.cursor
    · intro P hp
      rw [hpa]
      exact hc.matrixBase P hp
    · intro i j hi
      by_cases hlt : i.val < p.length
      · rw [hPa _ (prefix_footprint i j hlt), decode_old p w i j hlt]
        exact hc.digits i j hlt
      · have hi' : i.val = p.length := by simp only [List.length_cons] at hi; omega
        rw [decode_new p w i j hi', hi']
        have eq : r.stack + 2 * (p.length * x.n + (x.n - 1 - j.val)) + 1 =
            b + 2 * (x.n - 1 - j.val) + 1 := by dsimp only [b, rowStart]; omega
        rw [eq]
        exact hDa j
  have hheight : (w :: p).length + d = r.rows := by simp only [List.length_cons]; omega
  obtain ⟨k, z, hz, hWz, ⟨hzpc, hzf, _, hzout⟩, hfirst⟩ :=
    tree x r p w a (by rw [hpa]) hfa ⟨hp, hw, hnorm⟩ hheight
  have hZ : InlinedScan.Outcome r e 0 (child r p d w) a z k :=
    ⟨⟨_, by simpa only [Nat.zero_add] using hz, fun j hj => by
      have h := hWz j hj
      change Writes r (rowStart r (w :: p)) _ _ _ at h
      rwa [hend] at h⟩, hzout⟩
  have hfz := ParentAt.of_searchState hzf
  have hpz : z.mem rowBase = (b : ℤ) + 2 * x.n :=
    hfz.row.trans (by rw [hend, he'])
  have hez : z.mem rowEnd = (b : ℤ) + 4 * x.n - 2 :=
    hfz.last.trans (by rw [hend, he']; ring)
  obtain ⟨k₂, z', hpop, hpop₀, hpopEq, hpopSafe⟩ :=
    pop_row r b p.length z hb₁ hb (depth_fits hstep) hzpc hfz.depthValue hpz hez hfz.cells
  have hPop : InlinedScan.Outcome r e 6 (zeroTree x) z z' k₂ :=
    InlinedScan.Outcome.localRun hpop hb₀ (Or.inl le_rfl) hb' hpop₀ (by rw [hpopEq]; rfl)
  have ho := (hA.thenDo hZ).thenDo hPop
  rw [zeroTree_join, joinTree_zero] at ho
  refine ⟨_, z', ho, hc.move ho.1.keep (by dsimp [e, level]; omega)
    (by rw [hpopEq]; exact hfz.current.trans hc.current.symm) ?_ ?_, by rw [hpopEq], ?_⟩
  · rintro a (ha | ha | ha | ha | ha | ⟨ha, P, hP⟩) <;> subst a <;> rw [hpopEq]
    · exact hfz.cells.trans hc.cells.symm
    · exact hfz.base.trans hc.base.symm
    · exact hc.depthValue.symm
    · exact hc.row.symm
    · exact hc.last.symm
    · exact (hfz.matrixBase P hP).trans (hc.matrixBase P hP).symm
  · rw [hpopEq]
    exact hfz.cursor.trans (by rw [hend])

  · rw [hk₁]
    have heq : scanChildRow x.n b a = decodeRow r.E x.n w := funext hDa
    rw [← heq]
    refine .child hpc hc.depthValue ⟨hk₁ ▸ ha.iterate, hk₁ ▸ ha.defined⟩
      (hk₁ ▸ hpushSafe) (by rw [hpa]) ?_ ⟨w, heq, hfa, hp, hw, hnorm⟩
      ⟨hz.reach, hz.defined⟩ hfirst hzpc ?_
      ⟨hpop.iterate, hpop.defined⟩ hpopSafe hpop₀ ?_ (by rw [hpopEq])
    · rw [hpa]; rfl
    · have h := hfz.depthValue
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      exact h
    · rw [hpopEq]; rfl

private theorem trace_seal_row {x : Instance} {r : Route x} {p : List ℕ} {d w : ℕ} {q : ℤ}
    {c : Config} (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true)
    (hc : ParentAt r p ((level (rowStart r p) x.n : ℤ) - 2) c)
    (hpc : c.pc = (if x.n = 0 then scanEmptyRow r.bodyAt else scanLeaf r.bodyAt))
    (hqc : c.mem remainingNorm = q) (q₀ : 0 ≤ q) (qV : q ≤ r.valueCap)
    (hw : w < radix r.E ^ x.n) (hnorm : q + normSq r x.n w = target r p)
    (digits : Digits (rowStart r p) r.E x.n w c) :
    ∃ steps c',
      InlinedScan.Outcome r (level (rowStart r p) x.n) 12 (scanTree r p d 0 w q).outputState
        c c' steps ∧
      ParentAt r p ((level (rowStart r p) x.n : ℤ) - 2) c' ∧
      c'.pc = (if x.n = 0 then returnToParent r.bodyAt else nextTrial r.bodyAt) ∧
      TraceFor r p c steps (scanRows r.E x.n 0 w q) c' := by
  let b := rowStart r p
  let e := level b x.n
  have hstep : p.length < r.rows := by omega
  have hb₀ : r.stack ≤ b := by dsimp [b, rowStart]; omega
  have hb : b ≤ e := by simp [e, level]
  have hb' : b ≤ r.stack + 2 * (r.rows * x.n) :=
    active_stack (r := r) hstep (j := 0) (Nat.zero_le _)
  have hl : c.pc = scanLeaf r.bodyAt ∨ c.pc = scanEmptyRow r.bodyAt := by
    split at hpc
    · exact Or.inr hpc
    · exact Or.inl hpc
  obtain ⟨k, a, ha, hk, hEq⟩ := reach_leaf_test r b q c q₀ qV hqc hl
  have ho : InlinedScan.Outcome r e 2 (zeroTree x) c a k :=
    InlinedScan.Outcome.localRun ha hb₀ (Or.inl le_rfl) hb' hk (by rw [hEq])
  have hf := hc.move ho.1.keep hb (by rw [hEq]) (by rw [hEq]; scan_controls)
    (pos' := (e : ℤ) - 2) (by rw [hEq]; exact hc.cursor)
  have hsil : TraceFor r p c k [] a := by
    have hpa := congrArg Config.pc hEq
    dsimp only at hpa
    rcases hl with h | h
    · simp only [h] at hpa
      split at hpa <;> apply trace_local ha hb₀ h hpa hk <;> decide
    · have ne : c.pc ≠ scanLeaf r.bodyAt := by
        rw [h]; simp [scanEmptyRow, scanLeaf]
      simp only [ne, ↓reduceIte] at hpa
      split at hpa <;> apply trace_local ha hb₀ h hpa hk <;> decide
  by_cases hq : q = 0
  · have hnorm' : normSq r x.n w = target r p := by omega
    have hpc' : a.pc = enterChild r.bodyAt := by rw [hEq]; simp [hq]
    obtain ⟨l, c', hout, hf', hp', htrace⟩ :=
      trace_child_round_trip tree hd hp hf hpc' hw hnorm' (by rw [hEq]; exact digits)
    have hh := ho.thenDo hout
    rw [zeroTree_join] at hh
    refine ⟨k + l, c', ?_, hf', hp', ?_⟩
    · simpa only [scanTree, HadamardCount.Listing.Search.scanRow, hq, ↓reduceIte, zeroTree_join]
        using hh
    · simpa [scanRows, HadamardCount.Listing.Search.scanRow, hq] using trace_append hsil htrace
  · refine ⟨k, a, ?_, hf, ?_, ?_⟩
    · simpa only [scanTree, HadamardCount.Listing.Search.scanRow, hq, ↓reduceIte] using
        ho.weaken le_rfl (by decide : 2 ≤ 12)
    · rw [hEq]
      by_cases hn : x.n = 0
      · simp [hq, hpc, hn]
      · simp [hq, hpc, hn]

    · simpa [scanRows, HadamardCount.Listing.Search.scanRow, hq] using hsil

private theorem trace_start_coordinate {x : Instance} {r : Route x} {p : List ℕ} {j w : ℕ} {q : ℤ}
    {c : Config} (hp : p.length < r.rows) (hj : j < x.n)
    (hf : ParentAt r p ((level (rowStart r p) j : ℤ) - 2) c)
    (hpc : c.pc = (if j = 0 then r.bodyAt + 44 else r.bodyAt + 53))
    (q₀ : 0 ≤ q) (qV : q ≤ r.valueCap) (hq : c.mem remainingNorm = q)
    (hd : Digits (rowStart r p) r.E j w c) :
    ∃ steps a, InlinedScan.Outcome r (level (rowStart r p) j) 4 (zeroTree x) c a steps ∧
      TrialAt r p j w q r.E a ∧ a.pc = tryCoordinate r.bodyAt ∧ TraceFor r p c steps [] a := by
  let b := rowStart r p
  let f := level b j
  have hb₀ : r.stack ≤ b := by dsimp [b, rowStart]; omega
  have hb : b ≤ f := by dsimp [f, level]; omega
  have ha₀ : 128 ≤ f := le_trans (le_trans (stack_lo r) hb₀) hb
  have hbV := slot_le r hp
  have hh : f + 2 ≤ r.stack + 2 * (r.rows * x.n) := by
    have le := active_stack (r := r) hp (j := j + 1) hj
    dsimp only [f, level] at *
    omega
  obtain ⟨k, a, ha, hk, hEq⟩ :=
    openCoordinate r b j q c hj ((stack_lo r).trans hb₀) (by omega) q₀ qV
      hpc hf.cursor hq hf.ready.2.2.2.2.1
  have ho : InlinedScan.Outcome r f 4 (zeroTree x) c a k :=
    InlinedScan.Outcome.localRun ha (hb₀.trans hb) (Or.inr le_rfl) hh
      (hk.trans (by split <;> omega)) (by rw [hEq]; rfl)
  refine ⟨_, a, ho, ⟨hf.move ho.1.keep hb (by rw [hEq]; rfl) (by rw [hEq]; scan_controls)
    (pos' := (f : ℤ)) (by rw [hEq]; scan_norm; rfl), ?_, ?_,
    hd.keep ho.1.keep hf.ready hp hj.le le_rfl⟩,
    by rw [hEq], ?_⟩
  · change a.mem f = q
    rw [hEq]; scan_norm [b, f]
  · change a.mem (f + 1) = r.E
    rw [hEq]; scan_norm [b, f]

  · have hpa := congrArg Config.pc hEq
    dsimp only at hpa
    by_cases h : j = 0
    · simp only [h, ↓reduceIte] at hpc hk
      exact trace_local ha (hb₀.trans hb) hpc hpa hk (by decide)
    · simp only [h, ↓reduceIte] at hpc hk
      exact trace_local ha (hb₀.trans hb) hpc hpa hk (by decide)

private def TraceCoordinateSpec {x : Instance} (r : Route x) (p : List ℕ) (d k : ℕ) : Prop :=
  ∀ {j w : ℕ} {q : ℤ} {c : Config},
    j + (k + 1) = x.n → 0 ≤ q → q ≤ r.valueCap → w < radix r.E ^ j →
    q + normSq r j w = target r p →
    TrialAt r p j w q r.E c → c.pc = tryCoordinate r.bodyAt →
    let z := scanTree r p d (k + 1) w q
    ∃ steps c', InlinedScan.Outcome r (level (rowStart r p) j) z.ops z.outputState c c' steps ∧
      ParentAt r p ((level (rowStart r p) j : ℤ) - 2) c' ∧
      c'.pc = (if j = 0 then returnToParent r.bodyAt else nextTrial r.bodyAt) ∧
      TraceFor r p c steps (scanRows r.E x.n (k + 1) w q) c'

private theorem trace_trial_branch {x : Instance} {r : Route x} {p : List ℕ} {d k j w : ℕ}
    {q v : ℤ} {c : Config}
    (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true)
    (childCoordinate : ∀ k', k = k' + 1 → TraceCoordinateSpec r p d k')
    (hj : j + (k + 1) = x.n)
    (q₀ : 0 ≤ q) (qV : q ≤ r.valueCap) (v₁ : -(r.E : ℤ) ≤ v) (v₂ : v ≤ r.E)
    (hw : w < radix r.E ^ j) (hnorm : q + normSq r j w = target r p)
    (h : TrialAt r p j w q v c) (hpc : c.pc = tryCoordinate r.bodyAt) :
    ∃ steps c', InlinedScan.Outcome r (level (rowStart r p) (j + 1))
        ((oneTrial r p d k w q v).ops - 4) (oneTrial r p d k w q v).outputState c c' steps ∧
      TrialAt r p j w q v c' ∧ c'.pc = nextTrial r.bodyAt ∧
      TraceFor r p c steps (digitRows r.E x.n k w q v) c' := by
  let b := rowStart r p
  let g := level b (j + 1)
  let f := level b j
  have hp' : p.length < r.rows := by omega
  have hj' : j < x.n := by omega
  have hbg : b ≤ g := by simp [g, level]
  have hfg : f + 1 < g := by simp only [f, g, level]; omega
  have hfn : g ≤ level b x.n := by simp only [g, level]; omega
  have hlo : r.stack ≤ b := by simp [b, rowStart]
  have hb := slot_le r hp'
  have hhi := active_stack (r := r) hp' (j := 0) (Nat.zero_le _)
  obtain ⟨t, a, ha, ht, heq⟩ :=
    try_digit r b j v q c hj' ((stack_lo r).trans hlo) (by omega) q₀ qV v₁ v₂
      hpc h.parent.cursor h.parent.last h.residual h.digit
  have ho : InlinedScan.Outcome r g 6 (zeroTree x) c a t :=
    InlinedScan.Outcome.localRun ha hlo (Or.inl le_rfl) hhi ht (by rw [heq]; rfl)
  have haF := h.parent.move ho.1.keep hbg (by rw [heq]; rfl)
    (by rw [heq]; scan_controls) (pos' := (f : ℤ)) (by rw [heq]; exact h.parent.cursor)
  have keepTrial {a' : Config} {ops steps : ℕ} {z : Tree x}
      (hh : InlinedScan.Outcome r g ops z c a' steps) (hc : ParentAt r p (f : ℤ) a') :
      TrialAt r p j w q v a' := by
    refine ⟨hc, ?_, ?_, h.digits.keep hh.1.keep h.parent.ready hp' hj'.le (by change f ≤ g; omega)⟩
    · rw [hh.1.keep.keep_slot (p := p) h.parent.ready hp' (by simp [level])
        (by change f < level b x.n; omega) (by change f < g; omega)]
      exact h.residual
    · rw [hh.1.keep.keep_slot (p := p) h.parent.ready hp' (by dsimp [level]; omega)
        (by change f + 1 < level b x.n; omega) (by change f + 1 < g; omega)]
      exact h.digit
  have hSil : TraceFor r p c t [] a := by
    have he := congrArg Config.pc heq
    dsimp only at he
    split at he
    · split at he <;> apply trace_local ha hlo hpc he ht <;> decide
    · exact trace_local ha hlo hpc he ht (by decide)
  by_cases hfit : v * v ≤ q
  · let w' := extended r w v
    let q' := q - v * v
    have hq'₀ : 0 ≤ q' := by dsimp [q']; omega
    have hq'V : q' ≤ r.valueCap := by dsimp [q']; have := mul_self_nonneg v; omega
    have he' : a.mem remainingNorm = q' := by
      rw [heq]; scan_norm [hfit, q']; rfl
    have hw' := code_extend r hw v₁ v₂
    have hn' : q' + normSq r (j + 1) w' = target r p := by
      rw [show w' = extended r w v from rfl, norm_extend r v₁ v₂]
      dsimp [q']; omega
    have aTrial := keepTrial ho haF
    have d' : Digits b r.E (j + 1) w' a := aTrial.digits.extend aTrial.digit v₁ v₂
    have hpos : (f : ℤ) = (g : ℤ) - 2 := by simp [f, g, level]; ring
    have haF' : ParentAt r p ((g : ℤ) - 2) a := hpos ▸ haF
    cases k with
    | zero =>
      have hjLast : j + 1 = x.n := by omega
      have hgn : g = level b x.n := by simp [g, hjLast]
      have hn : x.n ≠ 0 := by omega
      have hpa : a.pc = (if x.n = 0 then scanEmptyRow r.bodyAt else scanLeaf r.bodyAt) := by
        rw [heq]; simp [hfit, hjLast, hn]
      rw [hgn] at haF'
      rw [hjLast] at hw' hn' d'
      obtain ⟨l, c', ho', hf', hp', hTrace⟩ :=
        trace_seal_row tree hd hp haF' hpa he' hq'₀ hq'V hw' hn' d'
      rw [← hgn] at ho' hf'
      have ho'' := ho.thenDo ho'
      rw [zeroTree_join] at ho''
      have hf'' : ParentAt r p (f : ℤ) c' := hpos.symm ▸ hf'
      have hops : 6 + 12 ≤ (oneTrial r p d 0 w q v).ops - 4 := by
        simp only [oneTrial, hfit, ↓reduceIte]
        omega
      refine ⟨t + l, c', ?_, keepTrial ho'' hf'', by simpa only [hn, ↓reduceIte] using hp', ?_⟩
      · simpa only [oneTrial, hfit, ↓reduceIte] using ho''.weaken le_rfl hops
      · simpa [digitRows, hfit, w', q', extended] using trace_append hSil hTrace
    | succ k =>
      have hgg : j + 1 < x.n := by omega
      have hj0 : j + 1 ≠ 0 := by omega
      have hpa : a.pc = (if j + 1 = 0 then r.bodyAt + 44 else r.bodyAt + 53) := by
        rw [heq]; have hn : j + 1 ≠ x.n := by omega
        simp [hfit, hn]
      obtain ⟨l, a', ha', hFa', hpa', hSil'⟩ :=
        trace_start_coordinate hp' hgg haF' hpa hq'₀ hq'V he' d'
      obtain ⟨m, c', hc', hFc', hpc', hTrace⟩ :=
        childCoordinate k rfl (by omega) hq'₀ hq'V hw' hn' hFa' hpa'
      have ho'' := (ho.thenDo ha').thenDo hc'
      rw [zeroTree_join, zeroTree_join] at ho''
      have hf'' : ParentAt r p (f : ℤ) c' := hpos.symm ▸ hFc'
      have hpc'' : c'.pc = nextTrial r.bodyAt := by simpa only [hj0, ↓reduceIte] using hpc'
      refine ⟨t + l + m, c', ?_, keepTrial ho'' hf'', hpc'', ?_⟩
      · simp only [oneTrial, hfit, ↓reduceIte]
        apply ho''.weaken le_rfl
        dsimp only [q']; omega
      · simpa [digitRows, hfit, w', q', extended] using
          trace_append (trace_append hSil hSil') hTrace
  · refine ⟨t, a, ?_, keepTrial ho haF, by rw [heq]; simp [hfit], ?_⟩
    · simp only [oneTrial, hfit, ↓reduceIte]
      exact ho.weaken le_rfl (by decide)
    · simpa [digitRows, hfit] using hSil

private theorem trace_trial_then_advance {x : Instance} {r : Route x} {p : List ℕ} {d k j w : ℕ}
    {q v : ℤ} {c : Config}
    (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true)
    (childCoordinate : ∀ k', k = k' + 1 → TraceCoordinateSpec r p d k')
    (hj : j + (k + 1) = x.n)
    (q₀ : 0 ≤ q) (qV : q ≤ r.valueCap) (v₁ : -(r.E : ℤ) ≤ v) (v₂ : v ≤ r.E)
    (hw : w < radix r.E ^ j) (hnorm : q + normSq r j w = target r p)
    (h : TrialAt r p j w q v c) (hpc : c.pc = tryCoordinate r.bodyAt) :
    let z := oneTrial r p d k w q v
    ∃ steps c', InlinedScan.Outcome r (level (rowStart r p) j) z.ops z.outputState c c' steps ∧
      TrialAt r p j w q (v - 1) c' ∧
      c'.pc = (if -(r.E : ℤ) < v then tryCoordinate r.bodyAt else r.bodyAt + 66) ∧
      TraceFor r p c steps (digitRows r.E x.n k w q v) c' := by
  let b := rowStart r p
  let f := level b j
  have hp' : p.length < r.rows := by omega
  have hlo : r.stack ≤ b := by simp [b, rowStart]
  have hbf : b ≤ f := by simp [f, level]
  have hbV := slot_le r hp'
  have hf₀ := ((stack_lo r).trans hlo).trans hbf
  have hfhi : f + 2 ≤ r.stack + 2 * (r.rows * x.n) := by
    have h₁ := active_stack (r := r) hp' (j := j + 1) (by omega)
    simp only [f, level] at *; omega
  obtain ⟨_, a, ho, ha, hapc, hTrace⟩ :=
    trace_trial_branch tree hd hp childCoordinate hj q₀ qV v₁ v₂ hw hnorm h hpc
  obtain ⟨t, c', hc', ht, heq⟩ := advance_digit r b j v a (by omega)
    ((stack_lo r).trans hlo) (by omega) v₁ v₂ hapc
    ha.parent.cursor ha.digit ha.parent.ready.2.2.2.2.2
  have hA : InlinedScan.Outcome r f 4 (zeroTree x) a c' t :=
    InlinedScan.Outcome.localRun hc' (hlo.trans hbf) (Or.inr le_rfl) hfhi ht.le (by rw [heq]; rfl)
  have hfg : f ≤ level b (j + 1) := by simp [f, level]
  have hO := (ho.weaken hfg le_rfl).thenDo hA
  rw [joinTree_zero] at hO
  refine ⟨_, c', hO.weaken le_rfl (by
    unfold oneTrial; split <;> simp only <;> omega), ?_, by rw [heq], ?_⟩
  swap
  · have he := congrArg Config.pc heq
    dsimp only at he
    have hs : TraceFor r p a t [] c' := by
      split at he <;> apply trace_local hc' (hlo.trans hbf) hapc he ht.le <;> decide
    simpa only [List.append_nil] using trace_append hTrace hs
  refine ⟨ha.parent.move hA.1.keep hbf (by rw [heq]; rfl) (by rw [heq]; scan_controls)
    (pos' := (f : ℤ)) (by rw [heq]; scan_norm [f, ha.parent.cursor]; rfl), ?_, ?_,
    ha.digits.keep hA.1.keep ha.parent.ready hp' (by omega) le_rfl⟩
  · change c'.mem f = q
    rw [heq]; scan_norm [f]; exact ha.residual
  · change c'.mem (f + 1) = v - 1
    rw [heq]; scan_norm [f]

private theorem trace_coordinate_from_child {x : Instance} {r : Route x} {p : List ℕ} {d k : ℕ}
    (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true)
    (childCoordinate : ∀ k', k = k' + 1 → TraceCoordinateSpec r p d k') :
    TraceCoordinateSpec r p d k := by
  intro j w q c hj q₀ qV hw hNorm h hpc
  let b := rowStart r p
  let f := level b j
  have hRow : p.length < r.rows := by omega
  have hlo : r.stack ≤ b := by simp [b, rowStart]
  have hbf : b ≤ f := by simp [f, level]
  have hhi : b ≤ r.stack + 2 * (r.rows * x.n) :=
    active_stack (r := r) hRow (j := 0) (Nat.zero_le _)
  have hbV := slot_le r hRow
  have run : ∀ (cnt : ℕ) (v : ℤ) (a : Config),
      cnt ≤ 2 * r.E + 1 → v + r.E + 1 = (cnt : ℤ) →
      TrialAt r p j w q v a →
      a.pc = (if cnt = 0 then r.bodyAt + 66 else tryCoordinate r.bodyAt) →
      let z := trials r p d k w q v cnt
      ∃ steps c', InlinedScan.Outcome r f (z.ops + 3) z.outputState a c' steps ∧
        ParentAt r p ((f : ℤ) - 2) c' ∧
        c'.pc = (if j = 0 then returnToParent r.bodyAt else nextTrial r.bodyAt) ∧
          TraceFor r p a steps ((Scan.down v cnt).flatMap (digitRows r.E x.n k w q)) c' := by
    intro cnt
    induction cnt with
    | zero =>
      intro v a _ _ ha hpa
      obtain ⟨t, c', hrun, hcnt, heq⟩ := returnCoordinate r b j a (by omega)
        ((stack_lo r).trans hlo) (by omega) hpa ha.parent.cursor ha.parent.row
      have hO : InlinedScan.Outcome r f 3 (zeroTree x) a c' t :=
        InlinedScan.Outcome.localRun hrun hlo (Or.inl le_rfl) hhi hcnt (by rw [heq]; rfl)
      refine ⟨_, c', hO, ha.parent.move hO.1.keep hbf (by rw [heq]; rfl)
        (by rw [heq]; scan_controls) (pos' := (f : ℤ) - 2) (by rw [heq]; rfl),
        by rw [heq], ?_⟩
      have he := congrArg Config.pc heq
      dsimp only at he
      simp only [Scan.down, List.flatMap_nil]
      split at he <;> apply trace_local hrun hlo hpa he hcnt <;> decide
    | succ cnt ih =>
      intro v a hcnt he ha hpa
      have hv₁ : -(r.E : ℤ) ≤ v := by omega
      have hv₂ : v ≤ r.E := by omega
      have hv : -(r.E : ℤ) < v ↔ cnt ≠ 0 := by omega
      obtain ⟨l, a', hA, ha', hp', hTrace⟩ :=
        trace_trial_then_advance tree hd hp childCoordinate hj q₀ qV hv₁ hv₂ hw hNorm ha (by
          simpa only [Nat.succ_ne_zero, ↓reduceIte] using hpa)
      have hpA : a'.pc = (if cnt = 0 then r.bodyAt + 66 else tryCoordinate r.bodyAt) := by
        rw [hp']; by_cases h : cnt = 0 <;> simp [hv, h]
      obtain ⟨m, c', hR, hF, hOut, hTrace'⟩ := ih (v - 1) a' (by omega) (by omega) ha' hpA
      refine ⟨l + m, c', ?_, hF, hOut, ?_⟩
      · simpa only [f, b, trials, Scan.down, List.foldr_cons, blend, Nat.add_assoc] using
          hA.thenDo hR
      · simpa only [Scan.down, List.flatMap_cons] using trace_append hTrace hTrace'
  obtain ⟨l, c', hR, hF, hPc, hTrace⟩ := run (2 * r.E + 1) r.E c le_rfl
    (by push_cast; ring) h (by simpa using hpc)
  refine ⟨l, c', ?_, hF, hPc, ?_⟩
  · rw [scan_as_trials r p d k w q q₀]
    simp only [blend, zeroTree_join]
    exact hR.weaken le_rfl (by omega)
  · rw [scanRows_succ q₀]
    exact hTrace

private theorem trace_coordinates {x : Instance} {r : Route x} {p : List ℕ} {d : ℕ}
    (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true) (k : ℕ) :
    TraceCoordinateSpec r p d k := by
  induction k with
  | zero => exact trace_coordinate_from_child tree hd hp (fun _ e => by omega)
  | succ k ih =>
    apply trace_coordinate_from_child tree hd hp
    intro k' hk
    have e : k' = k := by omega
    subst k'
    exact @ih

private theorem scan_run {x : Instance} {r : Route x} {p : List ℕ} {d : ℕ} {c : Config}
    (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true)
    (hf : SearchState r p c) (hpc : c.pc = startScan r.bodyAt) :
    let q := scanTree r p d x.n 0 (target r p)
    ∃ steps c', InlinedScan.Outcome r (rowStart r p)
        (q.ops + HadamardCount.Listing.Search.diagonalAccess p) q.outputState c c' steps ∧
      TraceFor r p c steps (scannedRows r.E x.n (target r p)) c' ∧
      SearchState r p c' ∧ c'.pc = returnToParent r.bodyAt := by
  let b := rowStart r p
  let q := target r p
  have hRow : p.length < r.rows := by omega
  have hdiag : 16 ≤ HadamardCount.Listing.Search.diagonalAccess p := by
    unfold HadamardCount.Listing.Search.diagonalAccess
    omega
  have hlo : r.stack ≤ b := by simp [b, rowStart]
  have hhi : b ≤ r.stack + 2 * (r.rows * x.n) :=
    active_stack (r := r) hRow (j := 0) (Nat.zero_le _)
  have hF := ParentAt.of_searchState hf
  obtain ⟨k, a, hRun, hcnt, heq⟩ := read_target r p c hRow hpc hf
  have hO : InlinedScan.Outcome r b 3 (zeroTree x) c a k :=
    InlinedScan.Outcome.localRun hRun hlo (Or.inl le_rfl) hhi hcnt.le (by rw [heq]; rfl)
  have hA := hF.move hO.1.keep le_rfl (by rw [heq]; rfl) (by rw [heq]; scan_controls)
    (pos' := (b : ℤ) - 2) (by rw [heq]; exact hF.cursor)
  have hqa : a.mem remainingNorm = q := by rw [heq]; rfl
  have hq₀ := target_nonneg hp hRow
  have hqV := target_fits hRow
  have hn0 : normSq r 0 0 = 0 := by simp [HadamardCount.Listing.Search.rowNormSq]
  have hSil : TraceFor r p c k [] a := by
    have he := congrArg Config.pc heq
    dsimp only at he
    split at he <;> apply trace_local hRun hlo hpc he hcnt.le <;> decide
  by_cases hn : x.n = 0
  · have he : level b x.n = b := by simp [level, hn]
    have hloc : a.pc = (if x.n = 0 then scanEmptyRow r.bodyAt else scanLeaf r.bodyAt) := by
      rw [heq]; simp [hn]
    have haF : ParentAt r p ((level b x.n : ℤ) - 2) a := by rw [he]; exact hA
    have hw0 : 0 < radix r.E ^ x.n := by simp [hn]
    have hNorm : q + normSq r x.n 0 = target r p := by rw [hn, hn0, add_zero]
    have hDigits : Digits b r.E x.n 0 a := by rw [hn]; intro i; exact i.elim0
    obtain ⟨l, c', hR, hF', hPc, hTrace⟩ :=
      trace_seal_row tree hd hp haF hloc hqa hq₀ hqV hw0 hNorm hDigits
    rw [he] at hR hF'
    have hOut := hO.thenDo hR
    rw [zeroTree_join] at hOut
    refine ⟨k + l, c', ?_, ?_, hF'.to_searchState, by simpa only [hn, ↓reduceIte] using hPc⟩
    · simp only [hn]
      exact hOut.weaken le_rfl (by omega)
    · simpa only [List.nil_append, scanRows, scannedRows, ← hn] using trace_append hSil hTrace
  · obtain ⟨k, hnk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hloc : a.pc = (if (0 : ℕ) = 0 then r.bodyAt + 44 else r.bodyAt + 53) := by
      rw [heq]; simp [hn]
    have hDigits : Digits b r.E 0 0 a := fun i => i.elim0
    obtain ⟨l, a', hR, hF', hPc, hSil'⟩ := trace_start_coordinate hRow (Nat.pos_of_ne_zero hn)
      (j := 0) (by simpa only [level, Nat.mul_zero, Nat.add_zero] using hA)
      hloc hq₀ hqV hqa hDigits
    have hNorm : q + normSq r 0 0 = target r p := by rw [hn0, add_zero]
    obtain ⟨m, c', hL, hC, hRet, hTrace⟩ := trace_coordinates tree hd hp k (by omega) hq₀ hqV
      (by simp) hNorm hF' hPc
    have hR' : InlinedScan.Outcome r b 4 (zeroTree x) a a' l := by simpa [level] using hR
    have hL' : InlinedScan.Outcome r b (scanTree r p d x.n 0 q).ops
        (scanTree r p d x.n 0 q).outputState a' c' m := by
      rw [hnk]
      simpa [level] using hL
    have hOut := (hO.thenDo hR').thenDo hL'
    rw [zeroTree_join, zeroTree_join] at hOut
    refine ⟨_, c', hOut.weaken le_rfl (by dsimp only [q]; omega), ?_, ?_, by simpa using hRet⟩
    · have hlist : scannedRows r.E x.n q = scanRows r.E x.n (k + 1) 0 q :=
        congrArg (fun m => scanRows r.E x.n m 0 q) hnk
      rw [hlist]
      simpa only [List.nil_append] using trace_append (trace_append hSil hSil') hTrace
    · apply ParentAt.to_searchState
      simpa only [level, Nat.mul_zero, Nat.add_zero] using hC

/-- Scan the next row and record its bounded rows at the entries to the child searches. -/
theorem scan_visits {x : Instance} {r : Route x} {p : List ℕ} {d : ℕ} {c : Config}
    (tree : TreeAt d) (hd : p.length + (d + 1) = r.rows)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true)
    (hf : SearchState r p c) (hpc : c.pc = startScan r.bodyAt) :
    ∃ k c', ListingScanTrace x.input r.bodyAt x.n (r.stack + 2 * (p.length * x.n)) p.length
        (ChildEntry r p) c k
        (scannedRows r.E x.n (HadamardCount.Listing.Search.nextTarget r.gram p)) c' ∧
      ListingSteps x.input c k c' ∧
      (∀ i < k, BeforeSearchReturn r.bodyAt p.length ((next listingProgram x.input)^[i] c)) ∧
      SearchState r p c' ∧ KeepsPrefix r p c c' ∧ c'.pc = returnToParent r.bodyAt := by
  obtain ⟨k, c', hRun, hTrace, hF, hPc⟩ := scan_run tree hd hp hf hpc
  have ⟨hsteps, _, hfirst⟩ := trace_before_return hTrace hf.2.2.2.2.2.2.1
  exact ⟨k, c', hTrace, hsteps, hfirst, hF, hRun.1.keep.prefix hf.1 hf.2.2.1 le_rfl, hPc⟩

end ScanTrace

/-- The listing machine scans the next row in radix order and restores the parent search state
after each child. The run fits the time and space charges of the functional scan. -/
theorem rowScan_contract : RowScanContract := by
  intro d tree x r p c hpc hf hp hd
  have hz := summary_eq r p d hp
  obtain ⟨k, c', hRun, hTrace, hF, hPc⟩ := ScanTrace.scan_run tree hd hp hf hpc
  let q := scanTree r p d x.n 0 (target r p)
  let z := r.meter (d + 1) p
  have hH := leaf_space_or_zero r (d + 1) p
  have hzout : z.outputState = q.outputState.outputState := by
    have h := congrArg (fun z : Tree x => z.outputState) hz
    exact h
  have hhigh : r.cells.card ≤ z.high := by
    have hh := stackWords_cells r p
    have h := congrArg MeteredSearch.high hz
    change z.high = stackFrameWords r.rows x.n x.D p + q.peak + q.outputState.high at h
    omega
  have hTime : z.spent - charge r.rows x.n x.D p =
      q.ops + HadamardCount.Listing.Search.diagonalAccess p + q.outputState.spent := by
    have h := congrArg MeteredSearch.spent hz
    change z.spent = q.ops +
        (charge r.rows x.n x.D p + HadamardCount.Listing.Search.diagonalAccess p) +
      q.outputState.spent at h
    omega
  have hKeep := hRun.1.keep.prefix hf.1 hf.2.2.1 le_rfl
  obtain ⟨_, hWithin, hWrites⟩ := hRun.1
  refine ⟨k, c', ?_, ?_, ⟨hPc, hF, hKeep, ?_⟩, ?_⟩
  · refine ⟨hWithin.reach, hWithin.defined, ?_, ?_⟩
    · rw [hTime, hzout]
      exact hWithin.time_le
    · intro j hj
      have hqH : q.outputState.outputState.high = 0 ∨
          (Phase.leaf.cells x.t x.n).card * (Leaf.leafWordBits x.t x.n x.b x.bc + 1) ≤
            q.outputState.outputState.high := by
        rw [← hzout]
        exact hH
      exact (space_for_writes (hWrites j hj) hqH).trans (by
        rw [hzout]
        gcongr)
  · intro j hj
    rw [hzout]
    exact hWrites j hj
  · rw [hzout]
    exact hRun.2
  · exact (ScanTrace.trace_before_return hTrace hf.2.2.2.2.2.2.1).2.2

end HadamardCount.Listing.Machine
