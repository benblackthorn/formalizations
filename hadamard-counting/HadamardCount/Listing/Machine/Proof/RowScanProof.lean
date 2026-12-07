/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
public import HadamardCount.Listing.Machine.Scan
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# The inlined row scan

At each coordinate, the scan tries values in decreasing order. If a trial's square
exceeds the remaining squared norm, the scan skips it. At a complete row, the scan
enters the child search only if the remaining squared norm is zero. For positive
width, it resumes trials at the last coordinate after the child returns or the
final norm test fails. For width zero, both cases reach the return instruction at
the scan's own depth. At positive depth, executing that instruction starts the
return to the parent. At depth zero, it branches to the halt instruction.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Reg Instructions RowScan
open scoped BigOperators Function

namespace InlinedScan

/-- Stack base address of the next row after prefix `p` on route `r`. -/
abbrev rowStart {x : Instance} (r : Route x) (p : List ℕ) : ℕ :=
  r.stack + 2 * (p.length * x.n)

/-- Stack address of coordinate slot `j` in a row starting at address `b`. -/
abbrev level (b j : ℕ) : ℕ := b + 2 * j

/-- Memory cells writable by local row-scan steps over stack range `[b, hi)`. -/
@[expose] def localCells (b hi : ℕ) (stackChange : Bool) : Finset ℕ :=
  (if stackChange then {depth} else ∅) ∪
    ({rowBase, rowEnd, levelAddress, trial, targetOffset, remainingNorm, trialSquare} ∪
      Finset.Ico b hi)

private theorem pow_dimensions (m n : ℕ) :
    m * m ≤ 2 ^ (2 * m + 2 * n) ∧ n * n ≤ 2 ^ (2 * m + 2 * n) ∧
    m * n ≤ 2 ^ (2 * m + 2 * n) ∧ m ≤ 2 ^ (2 * m + 2 * n) ∧
    n ≤ 2 ^ (2 * m + 2 * n) := by
  have hm := (Nat.lt_two_pow_self (n := m)).le
  have hn := (Nat.lt_two_pow_self (n := n)).le
  have h (k : ℕ) (hk : k ≤ 2 * m + 2 * n) : 2 ^ k ≤ 2 ^ (2 * m + 2 * n) :=
    Nat.pow_le_pow_right (by decide) hk
  refine ⟨?_, ?_, ?_, hm.trans (h m (by omega)), hn.trans (h n (by omega))⟩
  · exact (Nat.mul_le_mul hm hm).trans (by rw [← pow_add]; exact h _ (by omega))
  · exact (Nat.mul_le_mul hn hn).trans (by rw [← pow_add]; exact h _ (by omega))
  · exact (Nat.mul_le_mul hm hn).trans (by rw [← pow_add]; exact h _ (by omega))

private theorem word_bound {x : Instance} (r : Route x) :
    1000 ≤ r.valueCap ∧
    r.stack + 2 * ((r.rows + 1) * x.n) ≤ r.valueCap ∧ 128 + r.rows * r.rows ≤ r.valueCap ∧
    r.E + 1 ≤ r.valueCap ∧ r.E * r.E ≤ r.valueCap ∧ maxEntry r.gram ≤ r.valueCap := by
  let Q := 2 ^ (2 * r.rows + 2 * x.n)
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by decide)
  have hpow : Q * 1024 < 2 ^ r.W := by
    change 2 ^ (2 * r.rows + 2 * x.n) * 2 ^ 10 < 2 ^ r.W
    rw [← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have := Nat.le_mul_of_pos_left x.n (show 0 < gramBits r.gram + 2 by omega)
    unfold Route.W wordBits coreWidth
    omega
  obtain ⟨hmm, hnn, hmn, hm, hn⟩ := pow_dimensions r.rows x.n
  change r.rows * r.rows ≤ Q at hmm
  change x.n * x.n ≤ Q at hnn
  change r.rows * x.n ≤ Q at hmn
  change r.rows ≤ Q at hm
  change x.n ≤ Q at hn
  have hstack : r.stack + 2 * ((r.rows + 1) * x.n) ≤ Q * 1024 := by
    cases r <;> simp only [Route.stack, Route.rows, fullStackStart, candidateStart,
      eliminationStart, pivotStackStart, Nat.add_mul, Nat.mul_assoc] at * <;> omega
  have hlim := limit_le_pow_width r.gram (n := x.n)
    (radius_le_maxEntry x.D (some x.E) r.gram)
  have hlt : limit r.E x.n r.gram < 2 ^ r.W :=
    hlim.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le r.W 1))
  have hL : limit r.E x.n r.gram ≤ r.valueCap := by dsimp only [Route.valueCap]; omega
  unfold limit Route.valueCap at hL
  simp only [pow_two] at hL
  dsimp only [Route.valueCap]
  omega

private theorem bits_bound {x : Instance} (r : Route x) : bits (r.valueCap : ℤ) ≤ r.W := by
  unfold bits
  simp only [Int.natAbs_natCast]
  rw [Nat.size_le]
  have hp := Nat.one_le_pow r.W 2 (by decide)
  dsimp only [Route.valueCap]
  omega

private theorem small_pc {x : Instance} (r : Route x) : r.bodyAt + 78 ≤ 1000 := by
  cases r with
  | full =>
    change fullSearchAt + Code.Search.fullStart.length + 78 ≤ 1000
    simp only [fullSearchAt_eq]
    decide
  | pivot P =>
    change pivotSearchAt + Code.Search.pivotStart.length + 78 ≤ 1000
    simp only [pivotSearchAt_eq]
    decide

private def body {x : Instance} (r : Route x) : Program :=
  match r with
  | .full => Code.Search.searchBody r.bodyAt 4 .loadInput
  | .pivot _ => Code.Search.searchBody r.bodyAt pivotGramBase .load

private theorem body_placed {x : Instance} (r : Route x) :
    Placed listingProgram r.bodyAt (body r) := by
  cases r with
  | full =>
    intro i hi
    have h := fullSearch_placed (Code.Search.fullStart.length + i) (by
      change Code.Search.fullStart.length + i <
        (Code.Search.fullStart ++ body (.full (x := x)) ++ _).length
      simp only [List.length_append]; omega)
    rw [fullSearchBlock, Code.Search.fullCode, ← Nat.add_assoc, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h
    exact h.trans (List.getElem?_append_left hi)
  | pivot P =>
    intro i hi
    have h := pivotSearch_placed (Code.Search.pivotStart.length + i) (by
      change Code.Search.pivotStart.length + i <
        (Code.Search.pivotStart ++ body (.pivot P) ++ _).length
      simp only [List.length_append]; omega)
    rw [pivotSearchBlock, Code.Search.pivotCode, ← Nat.add_assoc, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h
    exact h.trans (List.getElem?_append_left hi)

private theorem body_fetch {x : Instance} (r : Route x) (i : ℕ) {ins : Instruction}
    (h : (body r)[i]? = some ins) :
    listingProgram[r.bodyAt + i]? = some ins :=
  (body_placed r).fetch h

private theorem local_subset {x : Instance} (r : Route x) {cut lo hi : ℕ} {stackChange : Bool}
    (hcl : hi ≤ lo ∨ cut ≤ lo) (hls : r.stack ≤ lo) (hh : hi ≤ r.stack + 2 * (r.rows * x.n)) :
    localCells lo hi stackChange ⊆ r.cells \ Finset.Ico r.stack cut := by
  intro a ha
  have hlow := stack_lo r
  have hsub : (if stackChange then {depth} else ∅ : Finset ℕ) ⊆ {depth} := by
    cases stackChange <;> simp
  rw [localCells, Finset.mem_union] at ha
  have ha : a ∈ ({depth, rowBase, rowEnd, levelAddress, trial, targetOffset,
      remainingNorm, trialSquare} : Finset ℕ) ∨ a ∈ Finset.Ico lo hi := by
    rcases ha with h | h
    · have he : a = depth := Finset.mem_singleton.mp (hsub h)
      exact Or.inl (he ▸ Finset.mem_insert_self _ _)
    · rw [Finset.mem_union] at h
      exact h.imp (fun h => Finset.mem_insert_of_mem h) id
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at ha
  rw [Finset.mem_sdiff]
  refine ⟨?_, ?_⟩
  · unfold Route.cells
    simp only [Finset.mem_union, Finset.mem_Ico]
    rcases ha with ha | ha
    · refine Or.inl (Or.inl ?_)
      rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;> subst a <;> decide
    · exact Or.inl (Or.inr (by omega))
  · simp only [Finset.mem_Ico]
    rcases ha with ha | ha
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;> subst a <;>
        simp [depth, rowBase, rowEnd, levelAddress, trial, targetOffset,
          remainingNorm, trialSquare] <;> omega
    · rcases hcl with hcl | hcl <;> omega

open Code.Search

private theorem fetch41 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 41]? =
      some (.compute .mul targetOffset (reg depth) (reg searchStride)) :=
  body_fetch r 41 (by cases r <;> rfl)
private theorem fetch43 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 43]? =
      some (.jumpIf .eq (reg rowCells) (lit 0) (scanEmptyRow r.bodyAt)) :=
  body_fetch r 43 (by cases r <;> rfl)
private theorem fetch44 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 44]? = some (.compute .add levelAddress (reg levelAddress) (lit 2)) :=
  body_fetch r 44 (by cases r <;> rfl)
private theorem fetch45 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 45]? = some (.store (offset 0 levelAddress) (reg remainingNorm)) :=
  body_fetch r 45 (by cases r <;> rfl)
private theorem fetch46 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 46]? = some (.store (offset 1 levelAddress) (reg searchBound)) :=
  body_fetch r 46 (by cases r <;> rfl)
private theorem fetch47 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 47]? = some (.load trial (offset 1 levelAddress)) :=
  body_fetch r 47 (by cases r <;> rfl)
private theorem fetch48 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 48]? = some (.compute .mul trialSquare (reg trial) (reg trial)) :=
  body_fetch r 48 (by cases r <;> rfl)
private theorem fetch49 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 49]? = some (.load remainingNorm (offset 0 levelAddress)) :=
  body_fetch r 49 (by cases r <;> rfl)
private theorem fetch50 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 50]? =
      some (.jumpIf .gt (reg trialSquare) (reg remainingNorm) (nextTrial r.bodyAt)) :=
  body_fetch r 50 (by cases r <;> rfl)
private theorem fetch51 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 51]? =
      some (.compute .sub remainingNorm (reg remainingNorm) (reg trialSquare)) :=
  body_fetch r 51 (by cases r <;> rfl)
private theorem fetch52 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 52]? =
      some (.jumpIf .eq (reg levelAddress) (reg rowEnd) (scanLeaf r.bodyAt)) :=
  body_fetch r 52 (by cases r <;> rfl)
private theorem fetch53 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 53]? = some (.compute .add levelAddress (reg levelAddress) (lit 2)) :=
  body_fetch r 53 (by cases r <;> rfl)
private theorem fetch54 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 54]? = some (.store (offset 0 levelAddress) (reg remainingNorm)) :=
  body_fetch r 54 (by cases r <;> rfl)
private theorem fetch55 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 55]? = some (.store (offset 1 levelAddress) (reg searchBound)) :=
  body_fetch r 55 (by cases r <;> rfl)
private theorem fetch56 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 56]? = some (.jump (tryCoordinate r.bodyAt)) :=
  body_fetch r 56 (by cases r <;> rfl)
private theorem fetch57 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 57]? =
      some (.jumpIf .ne (reg remainingNorm) (lit 0) (nextTrial r.bodyAt)) :=
  body_fetch r 57 (by cases r <;> rfl)
private theorem fetch58 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 58]? = some (.compute .add depth (reg depth) (lit 1)) :=
  body_fetch r 58 (by cases r <;> rfl)
private theorem fetch59 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 59]? = some (.compute .add rowBase (reg rowBase) (reg rowCells)) :=
  body_fetch r 59 (by cases r <;> rfl)
private theorem fetch60 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 60]? = some (.compute .add rowEnd (reg rowEnd) (reg rowCells)) :=
  body_fetch r 60 (by cases r <;> rfl)
private theorem fetch61 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 61]? = some (.jump (testNode r.bodyAt)) :=
  body_fetch r 61 (by cases r <;> rfl)
private theorem fetch62 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 62]? = some (.load trial (offset 1 levelAddress)) :=
  body_fetch r 62 (by cases r <;> rfl)
private theorem fetch63 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 63]? = some (.compute .sub trial (reg trial) (lit 1)) :=
  body_fetch r 63 (by cases r <;> rfl)
private theorem fetch64 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 64]? = some (.store (offset 1 levelAddress) (reg trial)) :=
  body_fetch r 64 (by cases r <;> rfl)
private theorem fetch65 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 65]? =
      some (.jumpIf .ge (reg trial) (reg negSearchBound) (tryCoordinate r.bodyAt)) :=
  body_fetch r 65 (by cases r <;> rfl)
private theorem fetch66 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 66]? = some (.compute .sub levelAddress (reg levelAddress) (lit 2)) :=
  body_fetch r 66 (by cases r <;> rfl)
private theorem fetch67 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 67]? =
      some (.jumpIf .lt (reg levelAddress) (reg rowBase) (returnToParent r.bodyAt)) :=
  body_fetch r 67 (by cases r <;> rfl)
private theorem fetch68 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 68]? = some (.jump (nextTrial r.bodyAt)) :=
  body_fetch r 68 (by cases r <;> rfl)
private theorem fetch69 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 69]? =
      some (.jumpIf .ne (reg remainingNorm) (lit 0) (returnToParent r.bodyAt)) :=
  body_fetch r 69 (by cases r <;> rfl)
private theorem fetch70 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 70]? = some (.jump (enterChild r.bodyAt)) :=
  body_fetch r 70 (by cases r <;> rfl)
private theorem fetch71 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 71]? = some (.jumpIf .eq (reg depth) (lit 0) (halt r.bodyAt)) :=
  body_fetch r 71 (by cases r <;> rfl)
private theorem fetch72 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 72]? = some (.compute .sub depth (reg depth) (lit 1)) :=
  body_fetch r 72 (by cases r <;> rfl)
private theorem fetch73 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 73]? = some (.compute .sub rowBase (reg rowBase) (reg rowCells)) :=
  body_fetch r 73 (by cases r <;> rfl)
private theorem fetch74 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 74]? = some (.compute .sub rowEnd (reg rowEnd) (reg rowCells)) :=
  body_fetch r 74 (by cases r <;> rfl)
private theorem fetch75 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 75]? =
      some (.jumpIf .eq (reg rowCells) (lit 0) (returnToParent r.bodyAt)) :=
  body_fetch r 75 (by cases r <;> rfl)
private theorem fetch76 {x : Instance} (r : Route x) :
    listingProgram[r.bodyAt + 76]? = some (.jump (nextTrial r.bodyAt)) :=
  body_fetch r 76 (by cases r <;> rfl)

/-- Weakest-precondition execution predicate for local row-scan steps on `[lo, hi)`. -/
abbrev Local {x : Instance} (r : Route x) (lo hi : ℕ) (c : Config)
    (post : ℕ → Config → Prop) (stackChange := false) :=
  Wp listingProgram x.input (r.valueCap) (localCells lo hi stackChange) c post

local syntax "scan_fits" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| scan_fits [$ts,*]) => `(tactic| fits [localCells, depth, rowBase, rowEnd,
      levelAddress, trial, targetOffset, remainingNorm, trialSquare, Reg.rowCells,
      searchBound, negSearchBound, Reg.searchStride, level, tryCoordinate,
      scanLeaf, nextTrial, scanEmptyRow, enterChild, returnToParent, testNode,
      startScan, Code.Search.halt, $ts,*])
  | `(tactic| scan_fits) => `(tactic| scan_fits [])

local syntax "scan_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| scan_norm [$ts,*]) => `(tactic| norm [depth, rowBase, rowEnd,
      levelAddress, trial, targetOffset, remainingNorm, trialSquare, Reg.rowCells,
      searchBound, negSearchBound, Reg.searchStride, $ts,*])
  | `(tactic| scan_norm) => `(tactic| scan_norm [])

local syntax "scan_cond" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| scan_cond [$ts,*]) => `(tactic| cond [depth, rowBase, rowEnd,
      levelAddress, trial, targetOffset, remainingNorm, trialSquare, Reg.rowCells,
      searchBound, negSearchBound, Reg.searchStride, $ts,*])
  | `(tactic| scan_cond) => `(tactic| scan_cond [])

private theorem square_le {v : ℤ} {E : ℕ} (h₁ : -(E : ℤ) ≤ v) (h₂ : v ≤ E) :
    v * v ≤ (E : ℤ) * E := by
  rcases le_total 0 v with hv | hv
  · exact mul_le_mul h₂ h₂ hv (by positivity)
  · calc v * v = (-v) * (-v) := by ring
         _ ≤ (E : ℤ) * E := mul_le_mul (by omega) (by omega) (by omega) (by positivity)

theorem try_digit {x : Instance} (r : Route x) (b j : ℕ) (v q : ℤ) (c : Config)
    (hj : j < x.n) (hlo : 128 ≤ b) (hb : b + 2 * x.n ≤ r.valueCap)
    (q₀ : 0 ≤ q) (qV : q ≤ r.valueCap)
    (v₁ : -(r.E : ℤ) ≤ v) (v₂ : v ≤ r.E)
    (hpc : c.pc = tryCoordinate r.bodyAt)
    (hf : c.mem levelAddress = level b j)
    (he : c.mem rowEnd = (b : ℤ) + 2 * x.n - 2)
    (hq : c.mem (level b j) = q) (hv : c.mem (level b j + 1) = v) :
    Local r b b c fun t c' =>
      t ≤ 6 ∧
      c' = { ((c.write trial v).write trialSquare (v * v)).write remainingNorm
          (if v * v ≤ q then q - v * v else q) with
        pc := if v * v ≤ q then
          if j + 1 = x.n then scanLeaf r.bodyAt else r.bodyAt + 53
        else nextTrial r.bodyAt } := by
  obtain ⟨hB, _, _, hEV, hSq, _⟩ := word_bound r
  have hpcB := small_pc r
  have hsq : v * v ≤ r.valueCap := (square_le v₁ v₂).trans (by exact_mod_cast hSq)
  have hsq₀ : 0 ≤ v * v := mul_self_nonneg _
  have hcell : b ≤ level b j := by dsimp [level]; omega
  have hcell' : level b j + 1 < b + 2 * x.n := by dsimp [level]; omega
  have h47 : listingProgram[c.pc]? = some (.load trial (offset 1 levelAddress)) := by
    rw [hpc]; exact fetch47 r
  refine Wp.load (a := level b j + 1) h47 (by scan_norm [hf]; omega) (by scan_fits [hf, hv])
    (by simp [localCells]) ?_
  scan_norm [hpc, hv]
  refine Wp.compute (fetch48 r) rfl (by scan_fits) (by simp [localCells]) ?_
  scan_norm
  refine Wp.load (a := level b j) (fetch49 r) ?_ (by scan_fits [hf, hq])
    (by simp [localCells]) ?_
  · scan_norm [hf]; omega
  scan_norm [hq, hcell]
  by_cases ht : v * v ≤ q
  · refine Wp.jumpIf_neg (fetch50 r) (by scan_cond [ht]) (by scan_fits) ?_
    refine Wp.compute (fetch51 r) rfl (by scan_fits) (by simp [localCells]) ?_
    scan_norm
    by_cases hn : j + 1 = x.n
    · refine Wp.jumpIf_pos (fetch52 r) (by scan_cond [hf, he, level, hn]) (by scan_fits [hf, he]) ?_
      apply Wp.done
      simp [ht, hn]
    · refine Wp.jumpIf_neg (fetch52 r) (by scan_cond [hf, he, level, hn]) (by scan_fits [hf, he]) ?_
      apply Wp.done
      simp [ht, hn]
  · refine Wp.jumpIf_pos (fetch50 r) (by scan_cond [ht]) (by scan_fits) ?_
    apply Wp.done
    simp [ht]

theorem advance_digit {x : Instance} (r : Route x) (b j : ℕ) (v : ℤ) (c : Config)
    (hj : j < x.n) (hlo : 128 ≤ b) (hb : b + 2 * x.n ≤ r.valueCap)
    (v₁ : -(r.E : ℤ) ≤ v) (v₂ : v ≤ r.E)
    (hpc : c.pc = nextTrial r.bodyAt) (hf : c.mem levelAddress = level b j)
    (hv : c.mem (level b j + 1) = v) (hne : c.mem negSearchBound = -(r.E : ℤ)) :
    Local r (level b j) (level b j + 2) c fun t c' =>
      t = 4 ∧
      c' = { (c.write trial (v - 1)).write (level b j + 1) (v - 1) with
        pc := if -(r.E : ℤ) < v then tryCoordinate r.bodyAt else r.bodyAt + 66 } := by
  obtain ⟨hB, _, _, hEV, _, _⟩ := word_bound r
  have hpcB := small_pc r
  have hcell : level b j + 1 < b + 2 * x.n := by dsimp [level]; omega
  have h62 : listingProgram[c.pc]? = some (.load trial (offset 1 levelAddress)) := by
    rw [hpc]; exact fetch62 r
  refine Wp.load (a := level b j + 1) h62 (by scan_norm [hf]; omega) (by scan_fits [hf, hv])
    (by simp [localCells]) ?_
  scan_norm [hpc, hv]
  refine Wp.compute (fetch63 r) rfl (by scan_fits) (by simp [localCells]) ?_
  scan_norm
  refine Wp.store (a := level b j + 1) (fetch64 r) (by scan_norm [hf]; omega)
    (by scan_fits [hf]) (by simp [localCells, Finset.mem_Ico]) ?_
  scan_norm
  by_cases h : -(r.E : ℤ) < v
  · refine Wp.jumpIf_pos (fetch65 r) (by scan_cond [hne, level]) (by scan_fits [hne]) ?_
    exact Wp.done (by simp [h])
  · refine Wp.jumpIf_neg (fetch65 r) (by scan_cond [hne, level]) (by scan_fits [hne]) ?_
    exact Wp.done (by simp [h])

theorem returnCoordinate {x : Instance} (r : Route x) (b j : ℕ) (c : Config)
    (hj : j < x.n) (hlo : 128 ≤ b) (hb : b + 2 * x.n ≤ r.valueCap)
    (hpc : c.pc = r.bodyAt + 66) (hf : c.mem levelAddress = level b j)
    (hbase : c.mem rowBase = b) :
    Local r b b c fun t c' =>
      t ≤ 3 ∧ c' = { c.write levelAddress ((level b j : ℤ) - 2) with
        pc := if j = 0 then returnToParent r.bodyAt else nextTrial r.bodyAt } := by
  obtain ⟨hB, _, _, _, _, _⟩ := word_bound r
  have hpcB := small_pc r
  have h66 : listingProgram[c.pc]? =
      some (.compute .sub levelAddress (reg levelAddress) (lit 2)) := by
    rw [hpc]; exact fetch66 r
  refine Wp.compute h66 rfl (by scan_fits [hf]) (by simp [localCells]) ?_
  scan_norm [hpc, hf]
  by_cases hz : j = 0
  · refine Wp.jumpIf_pos (fetch67 r) (by scan_cond [hbase, level, hz]) (by scan_fits [hbase]) ?_
    exact Wp.done (by simp [hz])
  · refine Wp.jumpIf_neg (fetch67 r) (by scan_cond [hbase, level]) (by scan_fits [hbase]) ?_
    refine Wp.jump (fetch68 r) (by scan_fits) ?_
    exact Wp.done (by simp [hz])

theorem reach_leaf_test {x : Instance} (r : Route x) (b : ℕ) (q : ℤ) (c : Config)
    (hq₀ : 0 ≤ q) (hqV : q ≤ r.valueCap) (hq : c.mem remainingNorm = q)
    (hpc : c.pc = scanLeaf r.bodyAt ∨ c.pc = scanEmptyRow r.bodyAt) :
    Local r b b c fun t c' =>
      t ≤ 2 ∧ c' = { c with pc :=
        if q = 0 then enterChild r.bodyAt else
          if c.pc = scanLeaf r.bodyAt then nextTrial r.bodyAt else returnToParent r.bodyAt } := by
  obtain ⟨hB, _, _, _, _, _⟩ := word_bound r
  have hpcB := small_pc r
  rcases hpc with hp | hp
  · have h57 : listingProgram[c.pc]? =
        some (.jumpIf .ne (reg remainingNorm) (lit 0) (nextTrial r.bodyAt)) := by
      rw [hp]; exact fetch57 r
    by_cases h : q = 0
    · refine Wp.jumpIf_neg h57 (by scan_cond [hq, h]) (by scan_fits [hq]) ?_
      exact Wp.done (by simp [h, hp])
    · refine Wp.jumpIf_pos h57 (by scan_cond [hq]) (by scan_fits [hq]) ?_
      exact Wp.done (by simp [h, hp])
  · have h69 : listingProgram[c.pc]? =
        some (.jumpIf .ne (reg remainingNorm) (lit 0) (returnToParent r.bodyAt)) := by
      rw [hp]; exact fetch69 r
    by_cases h : q = 0
    · refine Wp.jumpIf_neg h69 (by scan_cond [hq, h]) (by scan_fits [hq]) ?_
      have h70 : listingProgram[c.pc + 1]? = some (.jump (enterChild r.bodyAt)) := by
        rw [hp]; exact fetch70 r
      refine Wp.jump h70 (by scan_fits) ?_
      exact Wp.done (by simp [h])
    · refine Wp.jumpIf_pos h69 (by scan_cond [hq]) (by scan_fits [hq]) ?_
      have hpc' : c.pc ≠ scanLeaf r.bodyAt := by rw [hp]; unfold scanEmptyRow scanLeaf; omega
      exact Wp.done (by simp [h, hpc'])

theorem openCoordinate {x : Instance} (r : Route x) (b j : ℕ) (q : ℤ) (c : Config)
    (hj : j < x.n) (hlo : 128 ≤ b) (hb : b + 2 * x.n ≤ r.valueCap)
    (hq₀ : 0 ≤ q) (hqV : q ≤ r.valueCap)
    (hpc : c.pc = if j = 0 then r.bodyAt + 44 else r.bodyAt + 53)
    (hf : c.mem levelAddress = (level b j : ℤ) - 2)
    (hq : c.mem remainingNorm = q) (hE : c.mem searchBound = r.E) :
    Local r (level b j) (level b j + 2) c fun t c' =>
      t ≤ (if j = 0 then 3 else 4) ∧
      c' = { (((c.write levelAddress (level b j)).write (level b j) q).write
        (level b j + 1) r.E) with pc := tryCoordinate r.bodyAt } := by
  obtain ⟨hB, _, _, hEV, _, _⟩ := word_bound r
  have hpcB := small_pc r
  have hcell : 128 ≤ level b j := by dsimp [level]; omega
  have hcell' : level b j + 1 < b + 2 * x.n := by dsimp [level]; omega
  by_cases hz : j = 0
  · rw [ite_eq_left hz] at hpc
    refine Wp.compute (by rw [hpc]; exact fetch44 r) rfl (by scan_fits [hf])
      (by simp [localCells]) ?_
    scan_norm [hpc, hf, sub_add_cancel]
    refine Wp.store (a := level b j) (fetch45 r) (by scan_norm; omega)
      (by scan_fits [hq, hcell]) (by simp [localCells, Finset.mem_Ico]) ?_
    scan_norm [hq, hcell]
    refine Wp.store (a := level b j + 1) (fetch46 r) (by scan_norm [hcell]; omega)
      (by scan_fits [hE, hcell]) (by simp [localCells, Finset.mem_Ico]) ?_
    scan_norm [hE, hcell]
    exact Wp.done (by simp [hz])
  · rw [ite_eq_right hz] at hpc
    refine Wp.compute (by rw [hpc]; exact fetch53 r) rfl (by scan_fits [hf])
      (by simp [localCells]) ?_
    scan_norm [hpc, hf, sub_add_cancel]
    refine Wp.store (a := level b j) (fetch54 r) (by scan_norm; omega)
      (by scan_fits [hq, hcell]) (by simp [localCells, Finset.mem_Ico]) ?_
    scan_norm [hq, hcell]
    refine Wp.store (a := level b j + 1) (fetch55 r) (by scan_norm [hcell]; omega)
      (by scan_fits [hE, hcell]) (by simp [localCells, Finset.mem_Ico]) ?_
    scan_norm [hE, hcell]
    refine Wp.jump (fetch56 r) (by scan_fits) ?_
    exact Wp.done (by simp [hz])

theorem push_row {x : Instance} (r : Route x) (b d : ℕ) (c : Config)
    (hlo : 128 ≤ b) (hb : b + 4 * x.n ≤ r.valueCap) (hd : d + 1 ≤ r.valueCap)
    (hpc : c.pc = enterChild r.bodyAt) (hdepth : c.mem depth = d)
    (hbase : c.mem rowBase = b) (hend : c.mem rowEnd = (b : ℤ) + 2 * x.n - 2)
    (hcells : c.mem rowCells = 2 * x.n) :
    Local r b b c (stackChange := true) fun t c' =>
      t = 4 ∧ c' = { (((c.write depth (d + 1 : ℕ)).write rowBase
        (b + 2 * x.n : ℕ)).write rowEnd ((b : ℤ) + 4 * x.n - 2)) with
        pc := testNode r.bodyAt } ∧
      ∀ j < t, let q := (next listingProgram x.input)^[j] c
        BeforeSearchReturn r.bodyAt d q ∧ (q.pc = enterChild r.bodyAt → j = 0) := by
  obtain ⟨hB, _, _, _, _, _⟩ := word_bound r
  have hpcB := small_pc r
  refine Wp.compute (by rw [hpc]; exact fetch58 r) rfl (by scan_fits [hdepth])
    (by simp [localCells]) ?_
  scan_norm [hpc, hdepth]
  refine Wp.compute (fetch59 r) rfl (by scan_fits [hbase, hcells]) (by simp [localCells]) ?_
  scan_norm [hbase, hcells]
  refine Wp.compute (fetch60 r) rfl (by scan_fits [hend, hcells]) (by simp [localCells]) ?_
  scan_norm [hend, hcells]
  refine Wp.jump (fetch61 r) (by scan_fits) ?_
  have he : (b : ℤ) + 2 * x.n - 2 + 2 * x.n = b + 4 * x.n - 2 := by ring
  refine Wp.done ⟨rfl, by push_cast; simp [he], ?_⟩
  change c.pc = r.bodyAt + 58 at hpc
  intro j hj
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases e with rfl | rfl | rfl | rfl <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, BeforeSearchReturn,
      next, step, hpc, enterChild, fetch58 r, fetch59 r, fetch60 r, Instruction.exec,
      ArithOp.apply, Operand.val, Option.map_some, Option.getD_some, Config.write, hdepth,
      depth, rowBase, rowEnd, rowCells, Function.update_self,
      Function.update_of_ne (by decide : 33 ≠ 34),
      Function.update_of_ne (by decide : 33 ≠ 35), returnToParent, Nat.add_assoc] <;>
    first | omega | simp

theorem pop_row {x : Instance} (r : Route x) (b d : ℕ) (c : Config)
    (hlo : 128 ≤ b) (hb : b + 4 * x.n ≤ r.valueCap) (hd : d + 1 ≤ r.valueCap)
    (hpc : c.pc = returnToParent r.bodyAt) (hdepth : c.mem depth = (d : ℤ) + 1)
    (hbase : c.mem rowBase = (b : ℤ) + 2 * x.n)
    (hend : c.mem rowEnd = (b : ℤ) + 4 * x.n - 2)
    (hcells : c.mem rowCells = 2 * x.n) :
    Local r b b c (stackChange := true) fun t c' =>
      t ≤ 6 ∧ c' = { (((c.write depth d).write rowBase b).write rowEnd
        ((b : ℤ) + 2 * x.n - 2)) with
          pc := (if x.n = 0 then returnToParent r.bodyAt else nextTrial r.bodyAt) } ∧
      ∀ j < t, let q := (next listingProgram x.input)^[j] c
        BeforeSearchReturn r.bodyAt d q ∧ q.pc ≠ enterChild r.bodyAt := by
  obtain ⟨hB, _, _, _, _, _⟩ := word_bound r
  have hpcB := small_pc r
  refine Wp.jumpIf_neg (by rw [hpc]; exact fetch71 r) (by scan_cond [hdepth])
    (by scan_fits [hdepth]) ?_
  have h72 : listingProgram[c.pc + 1]? = some (.compute .sub depth (reg depth) (lit 1)) := by
    rw [hpc]; exact fetch72 r
  refine Wp.compute h72 rfl (by scan_fits [hdepth]) (by simp [localCells]) ?_
  scan_norm [hpc, hdepth, add_sub_cancel_right]
  refine Wp.compute (fetch73 r) rfl (by scan_fits [hbase, hcells]) (by simp [localCells]) ?_
  scan_norm [hbase, hcells, add_sub_cancel_right]
  refine Wp.compute (fetch74 r) rfl (by scan_fits [hend, hcells]) (by simp [localCells]) ?_
  scan_norm [hend, hcells]
  have he : (b : ℤ) + 4 * x.n - 2 - 2 * x.n = b + 2 * x.n - 2 := by ring
  have hsafe (j : ℕ) (hj : j < if x.n = 0 then 5 else 6) :
      let q := (next listingProgram x.input)^[j] c
      BeforeSearchReturn r.bodyAt d q ∧ q.pc ≠ enterChild r.bodyAt := by
    have hne : (d : ℤ) + 1 ≠ 0 := by omega
    have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      split at hj <;> omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, BeforeSearchReturn,
        next, step, hpc, returnToParent, fetch71 r, fetch72 r, fetch73 r, fetch74 r, fetch75 r,
        Instruction.exec, ArithOp.apply, Operand.val, Comparison.holds, Option.map_some,
        Option.getD_some, Config.write, hdepth, hne, decide_false, Bool.false_eq_true, ↓reduceIte,
        depth, rowBase, rowEnd, rowCells, Function.update_self,
        Function.update_of_ne (by decide : 33 ≠ 34),
        Function.update_of_ne (by decide : 33 ≠ 35),
        Function.update_of_ne (by decide : Reg.rowCells ≠ 33),
        Function.update_of_ne (by decide : Reg.rowCells ≠ 34),
        Function.update_of_ne (by decide : Reg.rowCells ≠ 35),
        Nat.add_assoc, hcells, enterChild, add_sub_cancel_right]
    all_goals
      first
      | omega
      | have hn : x.n ≠ 0 := by
          intro h
          simp [h] at hj
        have hwidth : 2 * (x.n : ℤ) ≠ 0 := by omega
        simp [hwidth]
  by_cases hn : x.n = 0
  · refine Wp.jumpIf_pos (fetch75 r) (by scan_cond [hcells, hn]) (by scan_fits [hcells]) ?_
    exact Wp.done ⟨by decide, by simp [hn], fun j hj => hsafe j (by simpa [hn] using hj)⟩
  · refine Wp.jumpIf_neg (fetch75 r) (by scan_cond [hcells]) (by scan_fits [hcells]) ?_
    refine Wp.jump (fetch76 r) (by scan_fits) ?_
    exact Wp.done ⟨by decide, by simp [hn, he], fun j hj => hsafe j (by simpa [hn] using hj)⟩

theorem slot_le {x : Instance} (r : Route x) {p : List ℕ} (hp : p.length < r.rows) :
    rowStart r p + 4 * x.n ≤ r.valueCap := by
  have h := (word_bound r).2.1
  have hp' := Nat.mul_le_mul_right x.n (show p.length + 2 ≤ r.rows + 1 by omega)
  rw [Nat.add_mul] at hp'
  dsimp only [rowStart]
  omega

theorem read_target {x : Instance} (r : Route x) (p : List ℕ) (c : Config)
    (hp : p.length < r.rows) (hpc : c.pc = startScan r.bodyAt)
    (h : SearchState r p c) :
    Local r (rowStart r p) (rowStart r p) c fun t c' =>
      t = 3 ∧ c' = { (c.write targetOffset (p.length * (r.rows + 1) : ℕ)).write
          remainingNorm (HadamardCount.Listing.Search.nextTarget r.gram p) with
        pc := if x.n = 0 then scanEmptyRow r.bodyAt else r.bodyAt + 44 } := by
  obtain ⟨hB, _, haddr, _, _, hgram⟩ := word_bound r
  have hpcB := small_pc r
  have hdepth := h.2.2.2.2.2.2.1
  have hwidth := h.2.2.2.2.1
  have hstride := h.1.2.2.1
  let idx := p.length * (r.rows + 1)
  have hi : idx ≤ r.rows * r.rows := by
    dsimp [idx]
    calc p.length * (r.rows + 1) = p.length * r.rows + p.length := by
          simp [Nat.mul_add]
      _ ≤ (p.length + 1) * r.rows := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ r.rows * r.rows := Nat.mul_le_mul_right _ hp
  have hr : 0 < r.rows := by omega
  have hr' : r.rows + 1 ≤ r.rows * r.rows + 1 := by
    have := Nat.mul_le_mul_left r.rows hr
    omega
  let q := HadamardCount.Listing.Search.nextTarget r.gram p
  have hq : q = r.gram ⟨p.length, hp⟩ ⟨p.length, hp⟩ := by
    simp [q, HadamardCount.Listing.Search.nextTarget, hp]
  have hqV : q.natAbs ≤ r.valueCap := hq ▸ (entry_le r.gram _ _).trans hgram
  have hidx : (p.length : ℤ) * ((r.rows : ℤ) + 1) = (idx : ℤ) := by
    simp [idx]
  refine Wp.compute (by rw [hpc]; exact fetch41 r) rfl (by scan_fits [hdepth, hstride, hidx])
    (by simp [localCells]) ?_
  scan_norm [hpc, hdepth, hstride, hidx]
  change Local r (rowStart r p) (rowStart r p)
    {c.write targetOffset idx with pc := r.bodyAt + 42} _
  have H : Local r (rowStart r p) (rowStart r p)
      {c.write targetOffset idx with pc := r.bodyAt + 42} fun t c' =>
        t = 1 ∧ c' = { (c.write targetOffset idx).write remainingNorm q with
          pc := r.bodyAt + 43 } := by
    cases r with
    | full =>
      have hrq : x.input (4 + idx) = q := by
        rw [hq, show 4 + idx = 4 + p.length * x.t + p.length by
          simp [idx, Route.rows, Nat.mul_add, Nat.add_assoc]]
        exact inputArray_gram x.n x.D x.B x.G ⟨p.length, hp⟩ ⟨p.length, hp⟩
      have hf := body_fetch (.full (x := x)) 42
        (ins := .loadInput remainingNorm (offset 4 targetOffset)) rfl
      refine Wp.loadInput (a := 4 + idx) hf (by scan_norm; push_cast; ring)
        (by rw [hrq]; scan_fits [Config.write]) (by simp [localCells]) ?_
      rw [hrq]
      exact Wp.done ⟨rfl, rfl⟩
    | pivot P =>
      have hg := h.1.1.2.2.2.2 ⟨p.length, hp⟩ ⟨p.length, hp⟩
      have hrq : c.mem (pivotGramBase + idx) = q := by
        rw [hq, show pivotGramBase + idx = pivotGramBase + P.r * p.length + p.length by
          simp [idx, Route.rows, Nat.mul_add, Nat.mul_comm, Nat.add_assoc]]
        exact hg
      have hrq' : (c.write targetOffset idx).mem (pivotGramBase + idx) = q := by
        change Function.update c.mem targetOffset (idx : ℤ) (pivotGramBase + idx) = q
        rw [Function.update_of_ne (by change 128 + idx ≠ 48; omega), hrq]
      have hf := body_fetch (.pivot P) 42
        (ins := .load remainingNorm (offset pivotGramBase targetOffset)) rfl
      refine Wp.load (a := pivotGramBase + idx) hf (by scan_norm; push_cast; ring)
        (by change InRange _ ((remainingNorm : ℤ) :: _ ++
              [((pivotGramBase + idx : ℕ) : ℤ),
                (c.write targetOffset idx).mem (pivotGramBase + idx)])
            rw [hrq']; scan_fits [Config.write, pivotGramBase]) (by simp [localCells]) ?_
      rw [hrq']
      exact Wp.done ⟨rfl, rfl⟩
  refine Wp.bind H ?_
  rintro t c' ⟨rfl, rfl⟩
  have hwidthV : 2 * x.n ≤ r.valueCap := by have := slot_le r hp; omega
  by_cases hn : x.n = 0
  · refine Wp.jumpIf_pos (fetch43 r) (by scan_cond [Config.write, hwidth, hn])
      (by scan_fits [Config.write, hwidth]) ?_
    exact Wp.done (by simp [hn, q, idx, Config.write])
  · refine Wp.jumpIf_neg (fetch43 r) (by scan_cond [Config.write, hwidth])
      (by scan_fits [Config.write, hwidth]) ?_
    exact Wp.done (by simp [hn, q, idx, Config.write])

/-- Bit-time cost factor per search instruction on route `r`. -/
abbrev wordCost {x : Instance} (r : Route x) : ℕ := (r.W + 1) ^ 2

/-- Write-footprint relation preserving stack addresses below `cut` and bounding cell widths. -/
@[expose] def Writes {x : Instance} (r : Route x) (cut H : ℕ) (c c' : Config) : Prop :=
  ∀ a, (c'.mem a = c.mem a ∧ (a ∈ c'.written ↔ a ∈ c.written)) ∨
    a ∈ c'.written ∧
      ((a ∈ r.cells ∧ a ∉ Finset.Ico r.stack cut ∧ cellBits (c'.mem a) ≤ r.W + 1) ∨
       (0 < H ∧ a ∈ Phase.leaf.cells x.t x.n ∧
          cellBits (c'.mem a) ≤ Leaf.leafWordBits x.t x.n x.b x.bc + 1))

private theorem Writes.mono {x : Instance} {r : Route x} {b b' H H' : ℕ} {c c' : Config}
    (h : Writes r b H c c') (hb : b' ≤ b) (hH : H ≤ H') : Writes r b' H' c c' := by
  intro a
  rcases h a with h | ⟨hw, h | h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hw, Or.inl ⟨h.1, fun ha => h.2.1 (by
      simp only [Finset.mem_Ico] at ha ⊢; omega), h.2.2⟩⟩
  · exact Or.inr ⟨hw, Or.inr ⟨lt_of_lt_of_le h.1 hH, h.2⟩⟩

theorem Writes.trans {x : Instance} {r : Route x} {b H : ℕ} {c c' c'' : Config}
    (h : Writes r b H c c') (h' : Writes r b H c' c'') : Writes r b H c c'' := by
  intro a
  rcases h' a with ⟨hm, hw⟩ | h'
  · rw [hm, hw]
    exact h a
  · exact Or.inr h'

theorem Writes.keep {x : Instance} {r : Route x} {b H : ℕ} {c c' : Config}
    (h : Writes r b H c c') {a : ℕ} (ha : a ∉ r.cells ∨ a ∈ Finset.Ico r.stack b)
    (hl : a ∉ Phase.leaf.cells x.t x.n) : c'.mem a = c.mem a := by
  rcases h a with h | ⟨_, h | h⟩
  · exact h.1
  · exact False.elim (ha.elim (fun hh => hh h.1) (fun hh => h.2.1 hh))
  · exact False.elim (hl h.2.1)

/-- Bounded execution trace from `c` to `c'` in `k` steps with cost at most `T` and `Writes`. -/
@[expose] def Trace {x : Instance} (r : Route x) (b H : ℕ) (c c' : Config) (k T : ℕ) : Prop :=
  ∃ S, Within listingProgram x.input x.size c k T S c' ∧
    ∀ j ≤ k, Writes r b H c ((next listingProgram x.input)^[j] c)

theorem Trace.weaken {x : Instance} {r : Route x} {b b' H H' k T T' : ℕ}
    {c c' : Config} (h : Trace r b H c c' k T) (hb : b' ≤ b) (hH : H ≤ H') (hT : T ≤ T') :
    Trace r b' H' c c' k T' := by
  obtain ⟨S, hw, hf⟩ := h
  exact ⟨S, { hw with time_le := hw.time_le.trans hT }, fun j hj => (hf j hj).mono hb hH⟩

theorem Trace.keep {x : Instance} {r : Route x} {b H k T : ℕ} {c c' : Config}
    (h : Trace r b H c c' k T) : Writes r b H c c' := by
  obtain ⟨S, hw, hf⟩ := h
  rw [← hw.reach]
  exact hf k le_rfl

theorem Trace.trans {x : Instance} {r : Route x} {b H k k' T T' : ℕ} {c c' c'' : Config}
    (h : Trace r b H c c' k T) (h' : Trace r b H c' c'' k' T') :
    Trace r b H c c'' (k + k') (T + T') := by
  obtain ⟨S, hw, hf⟩ := h
  obtain ⟨S', hw', hf'⟩ := h'
  have h1 : Within listingProgram x.input x.size c k T (max S S') c' :=
    { hw with space_le := fun j hj => (hw.space_le j hj).trans (le_max_left ..) }
  have h2 : Within listingProgram x.input x.size c' k' T' (max S S') c'' :=
    { hw' with space_le := fun j hj => (hw'.space_le j hj).trans (le_max_right ..) }
  refine ⟨max S S', h1.trans h2, ?_⟩
  intro j hj
  by_cases hj' : j ≤ k
  · exact hf j hj'
  · obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
    rw [iterate_shift, hw.reach]
    have ha := hf k le_rfl
    rw [hw.reach] at ha
    exact ha.trans (hf' i (by omega))

private theorem local_trace {x : Instance} {r : Route x} {lo hi b k : ℕ}
    {stackChange : Bool} {c c' : Config}
    (h : Runs listingProgram x.input (r.valueCap) (localCells lo hi stackChange) c k c')
    (hlo : r.stack ≤ lo) (hb : hi ≤ lo ∨ b ≤ lo) (hhi : hi ≤ r.stack + 2 * (r.rows * x.n)) :
    Trace r b 0 c c' k (wordCost r * k) := by
  have hbound := bits_bound r
  have hw := h.within (size := x.size) (S := space x.input x.size c + _ ) le_rfl
  refine ⟨_, { hw with time_le := hw.time_le.trans ?_ }, ?_⟩
  · rw [Nat.mul_comm (wordCost r)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · intro j hj a
    rcases h.agrees j hj a with h | ⟨hA, hw, hv⟩
    · exact Or.inl h
    · have hs := Finset.mem_sdiff.mp (local_subset r hb hlo hhi hA)
      exact Or.inr ⟨hw, Or.inl ⟨hs.1, hs.2, by
        unfold cellBits; have hh := bits_le_of_mem hv; omega⟩⟩

theorem leaf_space_or_zero {x : Instance} (r : Route x) (d : ℕ) (p : List ℕ) :
    let H := (r.meter d p).outputState.high
    H = 0 ∨ (Phase.leaf.cells x.t x.n).card * (Leaf.leafWordBits x.t x.n x.b x.bc + 1) ≤ H := by
  cases r with
  | full => exact Or.inl rfl
  | pivot P =>
    let r := Route.pivot P
    let C := (Phase.leaf.cells x.t x.n).card * (Leaf.leafWordBits x.t x.n x.b x.bc + 1)
    let emit (q : List ℕ) := Output.meteredWrite P x.D x.E x.bc x.G List.cons
      (compositionMatrix r.E P.r x.n q)
    have hem (q : List ℕ) (s : Output.Charges (List (ZMat x.t x.n))) : C ≤ (emit q s).high := by
      apply le_trans _ (le_max_left ..)
      unfold C Leaf.leafSpace
      rw [Nat.mul_comm ((Phase.leaf.cells x.t x.n).card)]
      apply Nat.mul_le_mul_left
      have := leaf_card x
      omega
    have hrun : ∀ (d : ℕ) (p : List ℕ) (s : Output.Charges (List (ZMat x.t x.n))),
        (s.high = 0 ∨ C ≤ s.high) →
        let z := HadamardCount.Listing.Search.run r.E x.n x.D r.gram emit d p s
        z.outputState.high = 0 ∨ C ≤ z.outputState.high := by
      intro d
      induction d with
      | zero =>
        intro p s hs
        simp only [HadamardCount.Listing.Search.run]
        split
        · exact Or.inr (hem p s)
        · exact hs
      | succ d ih =>
        intro p s hs
        simp only [HadamardCount.Listing.Search.run]
        split
        · let act := addChild (fun i a =>
            HadamardCount.Listing.Search.run r.E x.n x.D r.gram emit d (i :: p) a)
          have hact (i : ℕ) (a : MeteredSearch (Output.Charges (List (ZMat x.t x.n)))) :
              (a.outputState.high = 0 ∨ C ≤ a.outputState.high) →
              ((act i a).outputState.high = 0 ∨ C ≤ (act i a).outputState.high) :=
            ih _ _
          suffices ∀ k w q a, (a.outputState.high = 0 ∨ C ≤ a.outputState.high) →
              let u := HadamardCount.Listing.Search.scanRow r.E act k w q a
              u.outputState.outputState.high = 0 ∨ C ≤ u.outputState.outputState.high from
            this _ _ _ _ hs
          intro k
          induction k with
          | zero =>
            intro w q a ha
            simp only [HadamardCount.Listing.Search.scanRow]
            split
            · exact hact _ _ ha
            · exact ha
          | succ k ihk =>
            intro w q a ha
            simp only [HadamardCount.Listing.Search.scanRow]
            split
            · exact ha
            · rw [Scan.parts_eq_foldl]
              generalize Scan.values r.E = vs
              let f (a : RowScan.Charges (MeteredSearch (Output.Charges (List (ZMat x.t x.n)))))
                  (v : ℤ) := if (Part.ofInt v).value ^ 2 ≤ q then
                    let z := HadamardCount.Listing.Search.scanRow r.E act k
                      (w * radix r.E + partDigit r.E (Part.ofInt v))
                      (q - (Part.ofInt v).value ^ 2) a.outputState
                    (⟨z.outputState, a.ops + 24 + z.ops, max a.peak (20 + z.peak)⟩ :
                      RowScan.Charges _)
                  else ⟨a.outputState, a.ops + 24, a.peak⟩
              let good
                  (z : RowScan.Charges (MeteredSearch (Output.Charges (List (ZMat x.t x.n))))) :=
                z.outputState.outputState.high = 0 ∨ C ≤ z.outputState.outputState.high
              have hfold : ∀ z, good z → good (vs.foldl f z) := by
                induction vs with
                | nil => intro z hz; exact hz
                | cons v vs iv =>
                  intro z hz
                  simp only [List.foldl_cons]
                  apply iv
                  dsimp only [f, good]
                  split
                  · exact ihk _ _ _ hz
                  · exact hz
              exact hfold ⟨a, 6, 20⟩ ha
        · exact hs
    exact hrun d p ⟨[], 0, 0⟩ (Or.inl rfl)

theorem space_for_writes {x : Instance} {r : Route x} {b H : ℕ} {c c' : Config}
    (h : Writes r b H c c')
    (hH : H = 0 ∨ (Phase.leaf.cells x.t x.n).card * (Leaf.leafWordBits x.t x.n x.b x.bc + 1) ≤ H) :
    space x.input x.size c' ≤ space x.input x.size c + (r.W + 1) * r.cells.card + H := by
  let L := if H = 0 then ∅ else Phase.leaf.cells x.t x.n
  let U := c.written ∪ r.cells ∪ L
  let W := Leaf.leafWordBits x.t x.n x.b x.bc + 1
  let f (a : ℕ) :=
    (if a ∈ c.written then cellBits (c.mem a) else 0) +
    (if a ∈ r.cells then r.W + 1 else 0) + (if a ∈ L then W else 0)
  have hL : L.card * W ≤ H := by rcases hH with hh | hh <;> by_cases hn : H = 0 <;> simp_all [L, W]
  have hsub : c'.written ⊆ U := by
    intro a ha
    rcases h a with ⟨_, hh⟩ | ⟨_, hh | hh⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hh.mp ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh.1)
    · exact Finset.mem_union_right _ (by simpa [L, ne_of_gt hh.1] using hh.2.1)
  have hpoint : ∀ a ∈ c'.written, cellBits (c'.mem a) ≤ f a := by
    intro a ha
    rcases h a with ⟨hm, hh⟩ | ⟨_, hh | hh⟩
    · simp only [hm, f, hh.mp ha, ↓reduceIte]; omega
    · simp only [f, hh.1, ↓reduceIte]; have := hh.2.2; omega
    · have haL : a ∈ L := by simpa [L, ne_of_gt hh.1] using hh.2.1
      simp only [f, haL, ↓reduceIte]
      have := hh.2.2
      dsimp only [W]; omega
  have hsum := (Finset.sum_le_sum hpoint).trans (Finset.sum_le_sum_of_subset hsub)
  have htotal : ∑ a ∈ U, f a =
      (∑ a ∈ c.written, cellBits (c.mem a)) + r.cells.card * (r.W + 1) + L.card * W := by
    have h₁ : U ∩ c.written = c.written := Finset.inter_eq_right.mpr (by
      intro a ha; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    have h₂ : U ∩ r.cells = r.cells := Finset.inter_eq_right.mpr (by
      intro a ha; exact Finset.mem_union_left _ (Finset.mem_union_right _ ha))
    have h₃ : U ∩ L = L := Finset.inter_eq_right.mpr (by
      intro a ha; exact Finset.mem_union_right _ ha)
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_mem, h₁, h₂, h₃, Finset.sum_const,
      smul_eq_mul, Nat.mul_add]
  rw [htotal] at hsum
  rw [Nat.mul_comm (r.W + 1)]
  unfold space
  omega

private theorem route_cells_subset {x : Instance} {r : Route x} {c : Config}
    (h : r.readyToSearch c) : r.cells ⊆ Phase.search.cells x.t x.n := by
  cases r with
  | full =>
    intro a ha
    simp only [Route.cells, Route.stack, Route.rows, Finset.mem_union, Finset.notMem_empty,
      or_false, Phase.cells, Phase.registerBounds, Phase.arrays] at ha ⊢
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | pivot P =>
    have hr : P.r ≤ x.n := (Elimination.certifiedPlan_sound h.1.2.2.1).2.1
    have hm := Nat.mul_le_mul_right x.n hr
    intro a ha
    simp only [Route.cells, Route.stack, Route.rows, Finset.mem_union, Finset.mem_Ico,
      Phase.cells, Phase.registerBounds, Phase.arrays] at ha ⊢
    rcases ha with (h | h) | h
    · exact Or.inl h
    · refine Or.inr (Or.inl (Or.inr ⟨h.1, ?_⟩))
      simp only [pivotStackStart, eliminationStart, Nat.mul_assoc] at h ⊢
      omega
    · exact Or.inr (Or.inl (Or.inl ⟨h.1, by omega⟩))

theorem Writes.ready {x : Instance} {r : Route x} {b H : ℕ} {c c' : Config}
    (h : Writes r b H c c') (hr : r.readyToSearch c) : r.readyToSearch c' := by
  have keep {ph : Phase} (hs : ph ≠ .search) (hl : ph ≠ .leaf) {a : ℕ}
      (ha : a ∈ ph.cells x.t x.n) : c'.mem a = c.mem a :=
    h.keep (Or.inl fun hz => Finset.disjoint_left.mp (phase_cells_disjoint x.t x.n hs)
      ha (route_cells_subset hr hz)) (fun hz =>
        Finset.disjoint_left.mp (phase_cells_disjoint x.t x.n hl) ha hz)
  have hreg₁ (a : ℕ) (ha : a < 16) : c'.mem a = c.mem a :=
    keep (ph := .firstSetup) (by decide) (by decide) (by
      simp [Phase.cells, Phase.registerBounds, Phase.arrays, ha])
  have hreg₂ (a : ℕ) (ha : 16 ≤ a ∧ a < 24) : c'.mem a = c.mem a :=
    keep (ph := .secondSetup) (by decide) (by decide) (by
      simp [Phase.cells, Phase.registerBounds, Phase.arrays, ha])
  have hregE (a : ℕ) (ha : 56 ≤ a ∧ a < 104) : c'.mem a = c.mem a :=
    keep (ph := .elimination) (by decide) (by decide) (by
      exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ha))
  have hElim : EliminationState x c' := by
    have hElim := hr.1.2.1
    unfold EliminationState FirstSetupState at *
    rw [hreg₁ _ (by decide), hreg₁ _ (by decide), hreg₁ _ (by decide), hreg₁ _ (by decide),
      hregE _ (by decide), hregE _ (by decide), hregE _ (by decide), hregE _ (by decide),
      hregE _ (by decide), hregE _ (by decide), hregE _ (by decide), hregE _ (by decide),
      hregE _ (by decide), hregE _ (by decide), hregE _ (by decide), hregE _ (by decide)]
    exact hElim
  refine ⟨⟨hr.1.1, hElim, ?_⟩, ?_⟩
  · cases r with
    | full => trivial
    | pivot P =>
      obtain ⟨hp, hP, hG⟩ := hr.1.2.2
      have hc := Elimination.certifiedPlan_sound hp
      have hrt : P.r ≤ x.t := by
        simpa using Fintype.card_le_of_injective P.row hc.2.2.1
      have hrn := hc.2.1
      refine ⟨hp, ?_, ?_⟩
      · obtain ⟨_, _, _, _, _, _, hrows, _, _, _, hcoeff, _, _⟩ := hr.1.2.1
        simp only [PlanCells.Holds, planCells] at hP ⊢
        refine ⟨by rw [hregE _ (by decide)]; exact hP.1,
          by rw [hregE _ (by decide)]; exact hP.2.1,
          by rw [hregE _ (by decide)]; exact hP.2.2.1,
          by rw [hregE _ (by decide)]; exact hP.2.2.2.1, ?_, ?_⟩
        · intro a
          rw [hregE pivotRowsBase (by decide), hrows, Int.toNat_natCast]
          rw [keep (ph := .elimination) (by decide) (by decide)]
          · simpa only [hrows, Int.toNat_natCast] using hP.2.2.2.2.1 a
          · apply Finset.mem_union_right
            have ha := a.isLt
            simp only [Phase.arrays, Finset.mem_Ico, candidateStart]
            omega
        · intro i a
          have hcoeff' : c.mem coefficientsBase =
              ((eliminationStart x.n + 2 * x.t + 4 * x.t * x.t : ℕ) : ℤ) := by
            push_cast
            exact hcoeff
          rw [hregE coefficientsBase (by decide), hcoeff', Int.toNat_natCast]
          rw [keep (ph := .elimination) (by decide) (by decide)]
          · simpa only [hcoeff', Int.toNat_natCast] using hP.2.2.2.2.2 i a
          · apply Finset.mem_union_right
            have ha := a.isLt
            have hm := Nat.mul_le_mul hrt (show i.val + 1 ≤ x.t from i.isLt)
            rw [Nat.mul_add, Nat.mul_one] at hm
            simp only [Phase.arrays, Finset.mem_Ico, candidateStart, Nat.mul_assoc]
            omega
      · intro i j
        rw [keep (ph := .pivotCopy) (by decide) (by decide)]
        · exact hG i j
        · apply Finset.mem_union_right
          have hm := Nat.mul_le_mul_right P.r (show i.val + 1 ≤ P.r from i.isLt)
          have hn := Nat.mul_le_mul hrn hrn
          rw [Nat.add_mul, Nat.one_mul] at hm
          have hj := j.isLt
          rw [Nat.mul_comm i.val P.r] at hm
          simp only [Phase.arrays, Finset.mem_Ico, pivotMatrixStart]
          omega
  · rw [hreg₂ _ (by decide), hreg₂ _ (by decide), hreg₂ _ (by decide), hreg₂ _ (by decide),
      hreg₂ _ (by decide)]
    exact hr.2

theorem Writes.prefix {x : Instance} {r : Route x} {p : List ℕ} {b H : ℕ}
    {c c' : Config} (h : Writes r b H c c') (hc : r.readyToSearch c)
    (hp : p.length ≤ r.rows) (hb : rowStart r p ≤ b) : KeepsPrefix r p c c' := by
  intro a ha
  have hmul := Nat.mul_le_mul_right x.n hp
  have haa := Finset.mem_Ico.mp ha
  change r.stack ≤ a ∧ a < rowStart r p at haa
  have hs : a ∈ r.cells := by
    unfold Route.cells
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    unfold rowStart at haa
    exact Finset.mem_Ico.mpr ⟨haa.1, by omega⟩
  exact h.keep (Or.inr (Finset.mem_Ico.mpr ⟨haa.1, by omega⟩))
    (fun hl => Finset.disjoint_left.mp
      (phase_cells_disjoint x.t x.n (show Phase.search ≠ .leaf by decide))
      (route_cells_subset hc hs) hl)

/-- The search prefix while its cursor visits the coordinates of the next row. -/
structure ParentAt {x : Instance} (r : Route x) (p : List ℕ) (pos : ℤ)
    (c : Config) : Prop where
  ready : r.readyToSearch c
  current : c.current = []
  bounds : p.length ≤ r.rows
  codes : ∀ w ∈ p, w < radix r.E ^ x.n
  cells : c.mem rowCells = 2 * x.n
  base : c.mem stackBase = r.stack
  depthValue : c.mem depth = p.length
  row : c.mem rowBase = rowStart r p
  last : c.mem rowEnd = (rowStart r p : ℤ) + 2 * x.n - 2
  cursor : c.mem levelAddress = pos
  matrixBase : ∀ P, r = .pivot P → c.mem pivotMatrixBase = pivotMatrixStart x.n
  digits : ∀ (i : Fin r.rows) (j : Fin x.n), i.val < p.length →
    c.mem (r.stack + 2 * (i.val * x.n + (x.n - 1 - j.val)) + 1) =
      decode r.E r.rows x.n p i j

private theorem rowEnd_eq {x : Instance} (r : Route x) (p : List ℕ) :
    (r.stack : ℤ) + 2 * ((p.length + 1) * x.n) - 2 =
      (rowStart r p : ℤ) + 2 * x.n - 2 := by
  simp only [rowStart, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem ParentAt.of_searchState {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (h : SearchState r p c) : ParentAt r p ((rowStart r p : ℤ) - 2) c := by
  obtain ⟨hr, hc, hb, hcode, hn, hs, hd, hbase, he, hl, hm, hj⟩ := h
  refine ⟨hr, hc, hb, hcode, hn, hs, hd, hbase, he.trans (rowEnd_eq r p), by simpa using hl, ?_, hj⟩
  intro P hP
  subst r
  exact hm

theorem ParentAt.to_searchState {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (h : ParentAt r p ((rowStart r p : ℤ) - 2) c) : SearchState r p c := by
  refine ⟨h.ready, h.current, h.bounds, h.codes, h.cells, h.base, h.depthValue, h.row,
    h.last.trans (rowEnd_eq r p).symm, by simpa using h.cursor, ?_, h.digits⟩
  cases r with
  | full => trivial
  | pivot P => exact h.matrixBase P rfl

/-- Preservation of the search control registers between configurations `c` and `c'`. -/
@[expose] def FixedControls {x : Instance} (r : Route x) (c c' : Config) : Prop :=
  ∀ a, a = rowCells ∨ a = stackBase ∨ a = depth ∨ a = rowBase ∨ a = rowEnd ∨
    (a = pivotMatrixBase ∧ ∃ P, r = .pivot P) → c'.mem a = c.mem a

theorem prefix_footprint {x : Instance} {r : Route x} {p : List ℕ}
    (i : Fin r.rows) (j : Fin x.n) (hi : i.val < p.length) :
    r.stack + 2 * (i.val * x.n + (x.n - 1 - j.val)) + 1 ∈
      Finset.Ico r.stack (rowStart r p) := by
  have hn := j.isLt
  have hmul := Nat.mul_le_mul_right x.n hi
  change (i.val + 1) * x.n ≤ p.length * x.n at hmul
  rw [Nat.add_mul, Nat.one_mul] at hmul
  simp only [Finset.mem_Ico, rowStart]
  omega

theorem ParentAt.move {x : Instance} {r : Route x} {p : List ℕ}
    {pos pos' : ℤ} {c c' : Config} {b H : ℕ}
    (h : ParentAt r p pos c) (hw : Writes r b H c c') (hb : rowStart r p ≤ b)
    (hc : c'.current = c.current) (hctl : FixedControls r c c')
    (hpos : c'.mem levelAddress = pos') : ParentAt r p pos' c' := by
  refine ⟨hw.ready h.ready, hc.trans h.current, h.bounds, h.codes, ?_, ?_, ?_, ?_, ?_, hpos, ?_, ?_⟩
  · exact (hctl _ (Or.inl rfl)).trans h.cells
  · exact (hctl _ (Or.inr (Or.inl rfl))).trans h.base
  · exact (hctl _ (Or.inr (Or.inr (Or.inl rfl)))).trans h.depthValue
  · exact (hctl _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans h.row
  · exact (hctl _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans h.last
  · intro P hp
    exact (hctl _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, P, hp⟩)))))).trans
      (h.matrixBase P hp)
  · intro i j hi
    rw [hw.prefix h.ready h.bounds hb _ (prefix_footprint i j hi)]
    exact h.digits i j hi

/-- Stack representation of the first `j` coordinates of row code `w` at base `b`. -/
@[expose] def Digits (b E j w : ℕ) (c : Config) : Prop :=
  ∀ i : Fin j, c.mem (b + 2 * (j - 1 - i.val) + 1) = decodeRow E j w i

theorem Digits.extend {b E j w : ℕ} {c : Config} {v : ℤ}
    (h : Digits b E j w c) (hv : c.mem (level b j + 1) = v)
    (h₁ : -(E : ℤ) ≤ v) (h₂ : v ≤ E) :
    Digits b E (j + 1) (w * radix E + partDigit E (Part.ofInt v)) c := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [hv, Scan.decode_extend_zero E j w v h₁ h₂]
  · rw [Scan.decode_extend_succ E j w v h₁ h₂ i, ← h i]
    congr 2
    simp only [Fin.val_succ]; omega

theorem active_stack {x : Instance} {r : Route x} {p : List ℕ} {j : ℕ}
    (hp : p.length < r.rows) (hj : j ≤ x.n) :
    level (rowStart r p) j ≤ r.stack + 2 * (r.rows * x.n) := by
  have hm := Nat.mul_le_mul_right x.n hp
  change (p.length + 1) * x.n ≤ r.rows * x.n at hm
  rw [Nat.add_mul, Nat.one_mul] at hm
  dsimp [level, rowStart]
  omega

theorem Writes.keep_slot {x : Instance} {r : Route x} {p : List ℕ} {b H : ℕ} {c c' : Config}
    (h : Writes r b H c c') (hr : r.readyToSearch c) (hp : p.length < r.rows)
    {a : ℕ} (ha : rowStart r p ≤ a) (hat : a < level (rowStart r p) x.n) (hac : a < b) :
    c'.mem a = c.mem a := by
  have hb := active_stack (r := r) hp (j := x.n) le_rfl
  have hs : a ∈ r.cells := by
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    refine Finset.mem_Ico.mpr ⟨by dsimp [rowStart] at ha; omega, by omega⟩
  exact h.keep (Or.inr <| Finset.mem_Ico.mpr ⟨by dsimp [rowStart] at ha; omega, hac⟩)
    (fun hl => Finset.disjoint_left.mp
      (phase_cells_disjoint x.t x.n (show Phase.search ≠ .leaf by decide))
      (route_cells_subset hr hs) hl)

theorem Digits.keep {x : Instance} {r : Route x} {p : List ℕ}
    {j w b H : ℕ} {c c' : Config}
    (h : Digits (rowStart r p) r.E j w c) (hw : Writes r b H c c')
    (hr : r.readyToSearch c) (hp : p.length < r.rows) (hj : j ≤ x.n)
    (hc : level (rowStart r p) j ≤ b) : Digits (rowStart r p) r.E j w c' := by
  intro i
  rw [hw.keep_slot hr hp (by omega) (by dsimp [level]; have := i.isLt; omega)
    (by dsimp [level] at hc; have := i.isLt; omega)]
  exact h i

theorem decode_old {E m n : ℕ} (p : List ℕ) (w : ℕ) (i : Fin m) (j : Fin n)
    (hi : i.val < p.length) : decode E m n (w :: p) i j = decode E m n p i j := by
  rw [decode_row, decode_row, List.reverse_cons, List.getElem?_append_left (by simpa using hi)]

theorem decode_new {E m n : ℕ} (p : List ℕ) (w : ℕ) (i : Fin m) (j : Fin n)
    (hi : i.val = p.length) : decode E m n (w :: p) i j = decodeRow E n w j := by
  rw [decode_row, List.reverse_cons, List.getElem?_append_right (by simp [hi])]
  simp [hi]

private theorem fold_map {α σ τ : Type} (xs : List α) (f : σ → τ)
    (step : σ → α → σ) (step' : τ → α → τ)
    (h : ∀ s a, step' (f s) a = f (step s a)) (s : σ) :
    xs.foldl step' (f s) = f (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons, h, ih]

/-- Map function `f` over the output state of a `RowScan.Charges` value. -/
@[expose] def mapRow {σ τ : Type} (f : σ → τ) (s : RowScan.Charges σ) : RowScan.Charges τ :=
  ⟨f s.outputState, s.ops, s.peak⟩

private def mapTree {σ τ : Type} (f : σ → τ) (s : MeteredSearch σ) : MeteredSearch τ :=
  ⟨f s.outputState, s.spent, s.high⟩

theorem scanRow_map_all {σ τ : Type} (E : ℕ) (f : σ → τ)
    (emit : ℕ → σ → σ) (emit' : ℕ → τ → τ)
    (h : ∀ w s, emit' w (f s) = f (emit w s)) (k w : ℕ) (q : ℤ) (s : σ) :
    HadamardCount.Listing.Search.scanRow E emit' k w q (f s) =
      mapRow f (HadamardCount.Listing.Search.scanRow E emit k w q s) := by
  induction k generalizing w q s with
  | zero =>
    by_cases hq : q = 0 <;> simp [HadamardCount.Listing.Search.scanRow, hq, mapRow, h]
  | succ k ih =>
    by_cases hq : q < 0
    · simp [HadamardCount.Listing.Search.scanRow, hq, mapRow]
    · simp only [HadamardCount.Listing.Search.scanRow, hq, ↓reduceIte, Scan.parts_eq_foldl]
      change List.foldl _ (mapRow f (⟨s, 6, 20⟩ : RowScan.Charges σ)) _ = _
      apply fold_map _ (mapRow f)
      intro a v
      dsimp only [mapRow]
      split
      · rw [ih]; rfl
      · rfl

private theorem run_map_all {m E n : ℕ} {D : Alphabet} {G : ZMat m m} {σ τ : Type}
    (f : σ → τ) (emit : List ℕ → σ → σ) (emit' : List ℕ → τ → τ)
    (h : ∀ p s, emit' p (f s) = f (emit p s)) (d : ℕ) (p : List ℕ) (s : σ) :
    HadamardCount.Listing.Search.run E n D G emit' d p (f s) =
      mapTree f (HadamardCount.Listing.Search.run E n D G emit d p s) := by
  induction d generalizing p s with
  | zero =>
    by_cases hp : prefixTestPasses E n D G p = true <;>
      simp [HadamardCount.Listing.Search.run, hp, mapTree, h]
  | succ d ih =>
    by_cases hp : prefixTestPasses E n D G p = true
    · simp only [HadamardCount.Listing.Search.run, hp, ↓reduceIte]
      let a : MeteredSearch σ :=
        ⟨s, charge m n D p + HadamardCount.Listing.Search.diagonalAccess p, 0⟩
      let A := addChild (fun w t => HadamardCount.Listing.Search.run E n D G emit d (w :: p) t)
      let B := addChild (fun w t => HadamardCount.Listing.Search.run E n D G emit' d (w :: p) t)
      have e : ∀ w t, B w (mapTree f t) = mapTree f (A w t) := by
        intro w t
        simp only [A, B, addChild, mapTree, ih]
      have ee := scanRow_map_all E (mapTree f) A B e n 0
        (HadamardCount.Listing.Search.nextTarget G p) a
      let wrap {α : Type} (z : RowScan.Charges (MeteredSearch α)) : MeteredSearch α :=
        ⟨z.outputState.outputState, z.ops + z.outputState.spent,
          stackFrameWords m n D p + z.peak + z.outputState.high⟩
      change wrap (HadamardCount.Listing.Search.scanRow E B n 0 _ (mapTree f a)) =
        mapTree f (wrap (HadamardCount.Listing.Search.scanRow E A n 0 _ a))
      rw [ee]
      rfl
    · simp [HadamardCount.Listing.Search.run, hp, mapTree]

/-- Output-charge accumulator for matrices emitted on instance `x`. -/
abbrev Out (x : Instance) := Output.Charges (List (ZMat x.t x.n))
/-- Metered search summary for a subtree on instance `x`. -/
abbrev Tree (x : Instance) := MeteredSearch (Out x)

/-- Sequential composition of two output-charge accumulators. -/
@[expose] def joinOut {x : Instance} (a b : Out x) : Out x :=
  ⟨b.outputState ++ a.outputState, a.spent + b.spent, max a.high b.high⟩

/-- Empty output-charge accumulator with zero spent time and zero peak space. -/
@[expose] def zeroOut (x : Instance) : Out x := ⟨[], 0, 0⟩

private def emitRow {x : Instance} (r : Route x) (p : List ℕ) (s : Out x) : Out x :=
  match r with
  | .full => ⟨compositionMatrix r.E x.t x.n p :: s.outputState, s.spent, s.high⟩
  | .pivot P => Output.meteredWrite P x.D x.E x.bc x.G List.cons
      (compositionMatrix r.E P.r x.n p) s

private theorem emitRow_join {x : Instance} (r : Route x) (p : List ℕ) (a b : Out x) :
    emitRow r p (joinOut a b) = joinOut a (emitRow r p b) := by
  cases r with
  | full => rfl
  | pivot P =>
    simp only [emitRow, joinOut, Output.meteredWrite, Output.write]
    simp only [Nat.add_left_comm _ a.spent, max_left_comm _ a.high]
    cases Leaf.checked P x.D x.E x.G
        (compositionMatrix (Route.pivot P).E P.r x.n p) <;> rfl

private theorem meter_eq_run {x : Instance} (r : Route x) (d : ℕ) (p : List ℕ) :
    r.meter d p =
      HadamardCount.Listing.Search.run r.E x.n x.D r.gram (emitRow r) d p (zeroOut x) := by
  cases r with
  | pivot _ => rfl
  | full =>
    symm
    apply run_map_all (fun s => (⟨s, 0, 0⟩ : Out x))
      (fun q s => compositionMatrix (Route.full (x := x)).E x.t x.n q :: s)
      (emitRow (.full (x := x)))
    intro q s
    rfl

private theorem run_affine {x : Instance} (r : Route x) (d : ℕ) (p : List ℕ) (a : Out x) :
    HadamardCount.Listing.Search.run r.E x.n x.D r.gram (emitRow r) d p a =
      mapTree (joinOut a) (r.meter d p) := by
  rw [meter_eq_run]
  have h : joinOut a (zeroOut x) = a := by cases a; simp [joinOut, zeroOut]
  simpa only [h] using
    (run_map_all (joinOut a) (emitRow r) (emitRow r) (fun p s => emitRow_join r p a s)
      d p (zeroOut x))

/-- Empty metered search summary with zero output, time and peak space. -/
@[expose] def zeroTree (x : Instance) : Tree x := ⟨zeroOut x, 0, 0⟩

/-- Sequential composition of two metered search summaries. -/
@[expose] def joinTree {x : Instance} (a b : Tree x) : Tree x :=
  ⟨joinOut a.outputState b.outputState, a.spent + b.spent, max a.high b.high⟩

private theorem joinTree_assoc {x : Instance} (a b c : Tree x) :
    joinTree (joinTree a b) c = joinTree a (joinTree b c) := by
  simp [joinTree, joinOut, List.append_assoc, Nat.add_assoc, max_assoc]

theorem zeroTree_join {x : Instance} (a : Tree x) : joinTree (zeroTree x) a = a := by
  rcases a with ⟨⟨_, _, _⟩, _, _⟩
  simp [joinTree, zeroTree, joinOut, zeroOut]

/-- Metered search summary for child row code `w` appended to prefix `p` at depth `d`. -/
abbrev child {x : Instance} (r : Route x) (p : List ℕ) (d w : ℕ) : Tree x :=
  r.meter d (w :: p)

/-- Metered row-scan charges over `k` remaining coordinates starting from code `w` and norm `q`. -/
@[expose] def scanTree {x : Instance} (r : Route x) (p : List ℕ) (d k w : ℕ) (q : ℤ) :
    RowScan.Charges (Tree x) :=
  HadamardCount.Listing.Search.scanRow r.E (fun w a => joinTree a (child r p d w))
    k w q (zeroTree x)

theorem summary_eq {x : Instance} (r : Route x) (p : List ℕ) (d : ℕ)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true) :
    let Q := scanTree r p d x.n 0 (HadamardCount.Listing.Search.nextTarget r.gram p)
    r.meter (d + 1) p =
      ⟨Q.outputState.outputState,
        Q.ops + (charge r.rows x.n x.D p + HadamardCount.Listing.Search.diagonalAccess p) +
          Q.outputState.spent,
        stackFrameWords r.rows x.n x.D p + Q.peak + Q.outputState.high⟩ := by
  simp only [meter_eq_run, HadamardCount.Listing.Search.run, hp, ↓reduceIte]
  let Z : Tree x :=
    ⟨zeroOut x, charge r.rows x.n x.D p + HadamardCount.Listing.Search.diagonalAccess p, 0⟩
  let ad := addChild (fun i a =>
    HadamardCount.Listing.Search.run r.E x.n x.D r.gram (emitRow r) d (i :: p) a)
  let st (i : ℕ) (a : Tree x) := joinTree a (child r p d i)
  have hb : ∀ i (a : Tree x), ad i a = st i a := by
    intro i a
    simp only [ad, st, addChild, run_affine, mapTree, joinTree, Nat.add_comm, max_comm]
  have hj : joinTree Z (zeroTree x) = Z := by
    simp [joinTree, Z, zeroTree, joinOut, zeroOut]
  have he := scanRow_map_all r.E (joinTree Z) st ad (fun i a => by
    rw [hb]; exact joinTree_assoc Z a (child r p d i)) x.n 0
    (HadamardCount.Listing.Search.nextTarget r.gram p) (zeroTree x)
  rw [hj] at he
  let wrap (z : RowScan.Charges (Tree x)) : Tree x :=
    ⟨z.outputState.outputState, z.ops + z.outputState.spent,
      stackFrameWords r.rows x.n x.D p + z.peak + z.outputState.high⟩
  change wrap (HadamardCount.Listing.Search.scanRow r.E ad x.n 0 _ Z) = _
  rw [he]
  change wrap (mapRow (joinTree Z) (scanTree r p d x.n 0 _)) = _
  simp [wrap, mapRow, joinTree, joinOut, zeroOut, Z, Nat.add_assoc]

/-- Execution trace and appended output records matching `ops` scan steps and subtree `z`. -/
@[expose] def Outcome {x : Instance} (r : Route x) (b ops : ℕ) (z : Tree x)
    (c c' : Config) (k : ℕ) : Prop :=
  Trace r b z.outputState.high c c' k (wordCost r * (ops + z.spent) + z.outputState.spent) ∧
  c'.records = c.records ++ (z.outputState.outputState.map rowMajor).reverse

theorem Outcome.weaken {x : Instance} {r : Route x} {b b' ops ops' k : ℕ}
    {z : Tree x} {c c' : Config} (h : Outcome r b ops z c c' k) (hb : b' ≤ b) (ho : ops ≤ ops') :
    Outcome r b' ops' z c c' k :=
  ⟨h.1.weaken hb le_rfl (by gcongr), h.2⟩

theorem Outcome.thenDo {x : Instance} {r : Route x} {b a₁ a₂ k l : ℕ}
    {u v : Tree x} {c c' c'' : Config}
    (h : Outcome r b a₁ u c c' k) (h' : Outcome r b a₂ v c' c'' l) :
    Outcome r b (a₁ + a₂) (joinTree u v) c c'' (k + l) := by
  have ht := (h.1.weaken le_rfl (le_max_left u.outputState.high v.outputState.high) le_rfl).trans
    (h'.1.weaken le_rfl (le_max_right u.outputState.high v.outputState.high) le_rfl)
  constructor
  · apply ht.weaken le_rfl le_rfl
    simp only [joinTree, joinOut, Nat.mul_add]
    omega
  · rw [h'.2, h.2]
    simp [joinTree, joinOut, List.append_assoc]

theorem joinTree_zero {x : Instance} (z : Tree x) : joinTree z (zeroTree x) = z := by
  rcases z with ⟨⟨_, _, _⟩, _, _⟩
  simp [joinTree, zeroTree, joinOut, zeroOut]

theorem Outcome.localRun {x : Instance} {r : Route x} {lo hi b k ops : ℕ}
    {stackChange : Bool} {c c' : Config}
    (h : Runs listingProgram x.input (r.valueCap) (localCells lo hi stackChange) c k c')
    (hlo : r.stack ≤ lo) (hb : hi ≤ lo ∨ b ≤ lo) (hhi : hi ≤ r.stack + 2 * (r.rows * x.n))
    (hk : k ≤ ops) (hr : c'.records = c.records) :
    Outcome r b ops (zeroTree x) c c' k := by
  constructor
  · simpa only [zeroTree, zeroOut, Nat.add_zero] using
      (local_trace h hlo hb hhi).weaken (b' := b) (H' := 0) le_rfl le_rfl
        (Nat.mul_le_mul_left (wordCost r) hk)
  · simpa [zeroTree, zeroOut] using hr

theorem end_of_row {x : Instance} (r : Route x) (p : List ℕ) (w : ℕ) :
    rowStart r (w :: p) = level (rowStart r p) x.n := by
  simp [rowStart, level, Nat.add_mul, Nat.mul_add, Nat.add_assoc]

theorem depth_fits {x : Instance} {r : Route x} {p : List ℕ}
    (hp : p.length < r.rows) : p.length + 1 ≤ r.valueCap := by
  have h := (word_bound r).2.2.1
  have hm := Nat.le_mul_of_pos_right r.rows (show 0 < r.rows by omega)
  omega

/-- Target squared norm for the next row after prefix `p` on route `r`. -/
abbrev target {x : Instance} (r : Route x) (p : List ℕ) :=
  HadamardCount.Listing.Search.nextTarget r.gram p

/-- Squared Euclidean norm of the `j`-coordinate row code `w` on route `r`. -/
abbrev normSq {x : Instance} (r : Route x) (j w : ℕ) :=
  HadamardCount.Listing.Search.rowNormSq r.E j w

/-- Row code obtained by appending integer digit `v` to prefix code `w`. -/
abbrev extended {x : Instance} (r : Route x) (w : ℕ) (v : ℤ) :=
  w * radix r.E + partDigit r.E (Part.ofInt v)

theorem code_extend {x : Instance} (r : Route x) {j w : ℕ} {v : ℤ}
    (hw : w < radix r.E ^ j) (h₁ : -(r.E : ℤ) ≤ v) (h₂ : v ≤ r.E) :
    extended r w v < radix r.E ^ (j + 1) :=
  extend_fits r.E j w (Part.ofInt v) (Part.mag_ofInt_le r.E h₁ h₂) hw

theorem norm_extend {x : Instance} (r : Route x) {j w : ℕ} {v : ℤ}
    (h₁ : -(r.E : ℤ) ≤ v) (h₂ : v ≤ r.E) :
    normSq r (j + 1) (extended r w v) = normSq r j w + v * v := by
  simpa only [Part.value_ofInt, pow_two, add_comm] using
    HadamardCount.Listing.Search.rowNormSq_extend r.E j w (Part.ofInt v)
      (Part.mag_ofInt_le r.E h₁ h₂)

/-- Machine state invariant at coordinate `j` with residual norm `q` and current trial `v`. -/
structure TrialAt {x : Instance} (r : Route x) (p : List ℕ)
    (j w : ℕ) (q v : ℤ) (c : Config) : Prop where
  parent : ParentAt r p (level (rowStart r p) j : ℤ) c
  residual : c.mem (level (rowStart r p) j) = q
  digit : c.mem (level (rowStart r p) j + 1) = v
  digits : Digits (rowStart r p) r.E j w c

/-- Sequential composition of two metered row-scan charge summaries. -/
@[expose] def blend {x : Instance} (a b : RowScan.Charges (Tree x)) : RowScan.Charges (Tree x) :=
  ⟨joinTree a.outputState b.outputState, a.ops + b.ops, max a.peak b.peak⟩

private theorem blend_assoc {x : Instance} (a b c : RowScan.Charges (Tree x)) :
    blend (blend a b) c = blend a (blend b c) := by
  simp [blend, joinTree_assoc, Nat.add_assoc, max_assoc]

/-- Empty row-scan charge summary with zero operations and zero peak space. -/
@[expose] def scanZero (x : Instance) : RowScan.Charges (Tree x) := ⟨zeroTree x, 0, 0⟩

private theorem blend_zero {x : Instance} (a : RowScan.Charges (Tree x)) :
    blend a (scanZero x) = a := by
  cases a
  simp [blend, scanZero, joinTree_zero]

/-- Row-scan charges for testing a single coordinate value `v` against remaining norm `q`. -/
@[expose] def oneTrial {x : Instance} (r : Route x) (p : List ℕ) (d k w : ℕ)
    (q v : ℤ) : RowScan.Charges (Tree x) :=
  if v * v ≤ q then
    let z := scanTree r p d k (extended r w v) (q - v * v)
    ⟨z.outputState, 24 + z.ops, 20 + z.peak⟩
  else ⟨zeroTree x, 24, 0⟩

/-- Combined row-scan charges for `cnt` consecutive descending trials starting from `v`. -/
@[expose] def trials {x : Instance} (r : Route x) (p : List ℕ) (d k w : ℕ) (q v : ℤ)
    (cnt : ℕ) : RowScan.Charges (Tree x) :=
  (Scan.down v cnt).foldr (fun v a => blend (oneTrial r p d k w q v) a) (scanZero x)

private theorem fold_trials {x : Instance} (f : ℤ → RowScan.Charges (Tree x))
    (vs : List ℤ) (a : RowScan.Charges (Tree x)) :
    vs.foldl (fun a v => blend a (f v)) a =
      blend a (vs.foldr (fun v a => blend (f v) a) (scanZero x)) := by
  induction vs generalizing a with
  | nil => exact (blend_zero a).symm
  | cons v vs ih => simp only [List.foldl_cons, List.foldr_cons, ih, blend_assoc]

private theorem scan_from {x : Instance} (r : Route x) (p : List ℕ) (d k w : ℕ) (q : ℤ)
    (a : Tree x) :
    HadamardCount.Listing.Search.scanRow r.E (fun w a => joinTree a (child r p d w)) k w q a =
      mapRow (joinTree a) (scanTree r p d k w q) := by
  simpa only [joinTree_zero, scanTree] using
    (scanRow_map_all r.E (joinTree a) (fun w a => joinTree a (child r p d w))
      (fun w a => joinTree a (child r p d w)) (fun w b => joinTree_assoc a b _) k w q (zeroTree x))

theorem scan_as_trials {x : Instance} (r : Route x) (p : List ℕ) (d k w : ℕ)
    (q : ℤ) (hq : 0 ≤ q) :
    scanTree r p d (k + 1) w q =
      blend ⟨zeroTree x, 6, 20⟩ (trials r p d k w q r.E (2 * r.E + 1)) := by
  have hn : ¬q < 0 := by omega
  unfold scanTree
  simp only [HadamardCount.Listing.Search.scanRow, hn, ↓reduceIte,
    Scan.parts_eq_foldl, Part.value_ofInt]
  change (Scan.values r.E).foldl _ _ = _
  have step_eq (a : RowScan.Charges (Tree x)) (v : ℤ) :
      (if v ^ 2 ≤ q then
        let z := HadamardCount.Listing.Search.scanRow r.E (fun w a => joinTree a (child r p d w))
          k (extended r w v) (q - v ^ 2) a.outputState
        (⟨z.outputState, a.ops + 24 + z.ops, max a.peak (20 + z.peak)⟩ :
          RowScan.Charges (Tree x))
      else ⟨a.outputState, a.ops + 24, a.peak⟩) =
      blend a (oneTrial r p d k w q v) := by
    simp only [pow_two, oneTrial]
    split
    · rw [scan_from]
      simp [mapRow, blend, Nat.add_assoc]
    · simp [blend, joinTree_zero]
  simp_rw [step_eq]
  exact fold_trials _ _ _

theorem target_nonneg {x : Instance} {r : Route x} {p : List ℕ}
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true) (hb : p.length < r.rows) :
    0 ≤ target r p := by
  rw [prefixTestPasses_eq] at hp
  have hv : valid r.E x.n x.D r.gram p := of_decide_eq_true hp
  simpa only [target, HadamardCount.Listing.Search.nextTarget, hb, ↓reduceDIte] using
    hv.2.1 ⟨p.length, hb⟩

theorem target_fits {x : Instance} {r : Route x} {p : List ℕ} (hb : p.length < r.rows) :
    target r p ≤ r.valueCap := by
  have hv := (entry_le r.gram ⟨p.length, hb⟩ ⟨p.length, hb⟩).trans (word_bound r).2.2.2.2.2
  have hv' : (r.gram ⟨p.length, hb⟩ ⟨p.length, hb⟩) ≤ r.valueCap := by omega
  simpa only [target, HadamardCount.Listing.Search.nextTarget, hb, ↓reduceDIte] using hv'

end InlinedScan

end HadamardCount.Listing.Machine
