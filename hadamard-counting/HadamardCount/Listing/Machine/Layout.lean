/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.ProgramCode
public import HadamardCount.Listing.Machine.Block

/-!
# Memory layout of the listing program

Each phase has its own registers and arrays. The two searches are alternative runs of the
search phase and use the same registers, as do their second setups. The copy of the pivot
Gram matrix, the pivot matrix of a leaf and the pivot search stack lie below all arrays
whose bases depend on the height of the input Gram matrix.
-/

public section

namespace HadamardCount.Listing.Machine.Code

open Reg

/-- The phases that write memory. -/
inductive Phase where
  | firstSetup | secondSetup | pivotCopy | search | elimination | leaf
  deriving DecidableEq

/-- The lower and exclusive upper register addresses for each phase. -/
@[expose] def Phase.registerBounds : Phase → ℕ × ℕ
  | .firstSetup => (0, 16)
  | .secondSetup => (16, 24)
  | .pivotCopy => (24, 31)
  | .search => (31, 56)
  | .elimination => (56, 104)
  | .leaf => (104, 128)

/-- The cells of the arrays of each phase. -/
@[expose] def Phase.arrays (t n : ℕ) : Phase → Finset ℕ
  | .firstSetup | .secondSetup => ∅
  | .pivotCopy => Finset.Ico pivotGramBase (pivotMatrixStart n)
  | .search =>
    Finset.Ico (pivotMatrixStart n) (pivotMatrixStart n + n * n) ∪
      Finset.Ico (pivotStackStart n) (eliminationStart n) ∪
      Finset.Ico (fullStackStart t n + 2) (fullStackStart t n + 2 + 2 * (t * n))
  | .elimination => Finset.Ico (eliminationStart n) (candidateStart t n)
  | .leaf => Finset.Ico (candidateStart t n) (fullStackStart t n)

/-- The registers and array cells of a phase. -/
@[expose] def Phase.cells (t n : ℕ) (p : Phase) : Finset ℕ :=
  Finset.Ico p.registerBounds.1 p.registerBounds.2 ∪ p.arrays t n

/-- Distinct phases have disjoint sets of memory cells. -/
theorem phase_cells_disjoint (t n : ℕ) {p q : Phase} (h : p ≠ q) :
    Disjoint (p.cells t n) (q.cells t n) := by
  rw [Finset.disjoint_left]
  intro a hp hq
  cases p <;> cases q <;>
    simp_all only [ne_eq, not_true_eq_false, Phase.cells, Phase.registerBounds, Phase.arrays,
      Finset.mem_union, Finset.mem_Ico, Finset.notMem_empty, or_false, pivotMatrixStart,
      pivotGramBase, pivotStackStart, eliminationStart, candidateStart, fullStackStart,
      Nat.mul_assoc] <;>
    omega

/-! ## Block locations -/

private theorem place {pre block post : Program} {base : ℕ}
    (code : listingProgram = pre ++ block ++ post) (address : base = pre.length) :
    Placed listingProgram base block := by
  rw [code, address]
  exact (placed_append_left pre block).append_right post

private theorem len_startLoop (i : ℕ) (b : Operand) (d : ℕ) :
    (Elimination.startLoop i b d).length = 2 := rfl
private theorem len_nextLoop (i : ℕ) (b : Operand) (r : ℕ) :
    (Elimination.nextLoop i b r).length = 2 := rfl
private theorem len_checked (w f : ℕ) : (Elimination.checked w f).length = 2 := rfl
private theorem len_gridIndices (r c : ℕ) (n : Operand) :
    (Elimination.gridIndices r c n).length = 2 := rfl
private theorem len_gridRead (d : ℕ) (r c i : Operand) :
    (Elimination.gridRead d r c i).length = 3 := rfl
private theorem len_exactQuotient (f : ℕ) : (Elimination.exactQuotient f).length = 9 := rfl
private theorem len_fill (a v : ℕ) (c : Operand) (b : ℕ) :
    (Elimination.fill a v c b).length = 3 := rfl
private theorem len_grid (a v : ℕ) (c n : Operand) (p : ℕ) (cell : Program) :
    (Elimination.grid a v c n p cell).length = 2 + cell.length + 3 := by
  simp only [Elimination.grid, List.length_append, len_gridIndices, len_fill]
private theorem len_checkAll (b : Operand) (c r : ℕ) (test : Program) :
    (Elimination.checkAll b c r test).length = 1 + test.length + 2 + 2 := by
  simp only [Elimination.checkAll, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, len_nextLoop]
private theorem len_dotSum (a d f : ℕ) : (Elimination.dotSum a d f).length = 8 := rfl

private theorem len_firstSetup_code (a b c d : ℕ) :
    (FirstSetup.code a b).length = (FirstSetup.code c d).length := rfl

/-- The length of the elimination block is independent of its jump labels. -/
theorem elimination_code_length (a b c : ℕ) : (Elimination.code a b c).length = 220 := by
  unfold Elimination.code
  simp only [List.length_append, len_startLoop, len_nextLoop, len_checked, len_gridIndices,
    len_gridRead, len_exactQuotient, len_fill, len_grid, len_checkAll, len_dotSum,
    List.length_cons, List.length_nil, Nat.reduceAdd]

/-- The entry address of the full search setup. -/
theorem fullSetupAt_eq : fullSetupAt = 261 := by
  rw [fullSetupAt, elimination_code_length]
  rfl

/-- The entry address of the pivot search setup. -/
theorem pivotSetupAt_eq : pivotSetupAt = 282 := by
  rw [pivotSetupAt, fullSetupAt_eq]
  rfl

/-- The entry address of the pivot Gram copy. -/
theorem pivotCopyAt_eq : pivotCopyAt = 303 := by
  rw [pivotCopyAt, pivotSetupAt_eq]
  rfl

/-- The entry address of the full search block. -/
theorem fullSearchAt_eq : fullSearchAt = 318 := by
  rw [fullSearchAt, pivotCopyAt_eq]
  rfl

/-- The entry address of the pivot search block. -/
theorem pivotSearchAt_eq : pivotSearchAt = 413 := by
  simp only [pivotSearchAt, fullSearchAt_eq, Search.fullCode, List.length_append]
  rfl

/-- The entry address of the leaf check block. -/
theorem leafAt_eq : leafAt = 512 := by
  simp only [leafAt, pivotSearchAt_eq, Search.pivotCode, List.length_append]
  rfl

private theorem len_elimination_code (a b c a' b' c' : ℕ) :
    (Elimination.code a b c).length = (Elimination.code a' b' c').length :=
  (elimination_code_length a b c).trans (elimination_code_length a' b' c').symm

private theorem len_secondSetup_code (a b a' b' : ℕ) (x : Operand) (z : ℕ)
    (op : ℕ → Address → Instruction) :
    (SecondSetup.code a b x z op).length = (SecondSetup.code a' b' x z op).length := rfl

private theorem len_pivotCopy_code (a b a' b' : ℕ) :
    (PivotCopy.code a b).length = (PivotCopy.code a' b').length := rfl

private theorem len_fullSearch_code (a a' : ℕ) :
    (Search.fullCode a).length = (Search.fullCode a').length := by
  simp only [Search.fullCode, List.length_append]
  rfl

private theorem len_firstSetup : (FirstSetup.code 0 0).length = firstSetupBlock.length :=
  len_firstSetup_code _ _ _ _

private theorem len_elimination :
    (Elimination.code 0 0 0).length = eliminationBlock.length :=
  len_elimination_code _ _ _ _ _ _

private theorem len_fullSetup :
    (SecondSetup.code 0 0 (inp 0) 4 .loadInput).length = fullSetupBlock.length :=
  len_secondSetup_code _ _ _ _ _ _ _

private theorem len_pivotSetup :
    (SecondSetup.code 0 0 (reg rank) pivotGramBase .load).length = pivotSetupBlock.length :=
  len_secondSetup_code _ _ _ _ _ _ _

private theorem len_pivotCopy : (PivotCopy.code 0 0).length = pivotCopyBlock.length :=
  len_pivotCopy_code _ _ _ _

private theorem len_fullSearch : (Search.fullCode 0).length = fullSearchBlock.length :=
  len_fullSearch_code _ _

/-- The instructions of the first setup start at its entry label. -/
theorem firstSetup_placed : Placed listingProgram firstSetupAt firstSetupBlock := by
  apply place
    (pre := [])
    (post := eliminationBlock ++ fullSetupBlock ++ pivotSetupBlock ++ pivotCopyBlock ++
      fullSearchBlock ++ pivotSearchBlock ++ leafBlock)
  · simp [listingProgram, List.append_assoc]
  · simp [firstSetupAt]

/-- The instructions of the elimination start at its entry label. -/
theorem elimination_placed : Placed listingProgram eliminationAt eliminationBlock := by
  apply place
    (pre := firstSetupBlock)
    (post := fullSetupBlock ++ pivotSetupBlock ++ pivotCopyBlock ++ fullSearchBlock ++
      pivotSearchBlock ++ leafBlock)
  · simp [listingProgram, List.append_assoc]
  · simp only [eliminationAt, firstSetupAt, len_firstSetup, Nat.zero_add]

/-- Fetch an instruction of the elimination block at its program address. -/
theorem fetch_elimination {i : ℕ} {a : Instruction}
    (h : eliminationBlock[i]? = some a) :
    listingProgram[eliminationAt+i]? = some a := elimination_placed.fetch h

/-- The instructions of the second setup of the full search start at its entry label. -/
theorem fullSetup_placed : Placed listingProgram fullSetupAt fullSetupBlock := by
  apply place
    (pre := firstSetupBlock ++ eliminationBlock)
    (post := pivotSetupBlock ++ pivotCopyBlock ++ fullSearchBlock ++ pivotSearchBlock ++ leafBlock)
  · simp [listingProgram, List.append_assoc]
  · simp only [fullSetupAt, eliminationAt, firstSetupAt, len_firstSetup, len_elimination,
      List.length_append, Nat.zero_add]

/-- The instructions of the second setup of the pivot search start at its entry label. -/
theorem pivotSetup_placed : Placed listingProgram pivotSetupAt pivotSetupBlock := by
  apply place
    (pre := firstSetupBlock ++ eliminationBlock ++ fullSetupBlock)
    (post := pivotCopyBlock ++ fullSearchBlock ++ pivotSearchBlock ++ leafBlock)
  · simp [listingProgram, List.append_assoc]
  · simp only [pivotSetupAt, fullSetupAt, eliminationAt, firstSetupAt, len_firstSetup,
      len_elimination, len_fullSetup, List.length_append, Nat.zero_add]

/-- The instructions of the pivot Gram copy start at its entry label. -/
theorem pivotCopy_placed : Placed listingProgram pivotCopyAt pivotCopyBlock := by
  apply place
    (pre := firstSetupBlock ++ eliminationBlock ++ fullSetupBlock ++ pivotSetupBlock)
    (post := fullSearchBlock ++ pivotSearchBlock ++ leafBlock)
  · simp [listingProgram, List.append_assoc]
  · simp only [pivotCopyAt, pivotSetupAt, fullSetupAt, eliminationAt, firstSetupAt, len_firstSetup,
      len_elimination, len_fullSetup, len_pivotSetup, List.length_append, Nat.zero_add]

/-- The instructions of the full search start at its entry label. -/
theorem fullSearch_placed : Placed listingProgram fullSearchAt fullSearchBlock := by
  apply place
    (pre := firstSetupBlock ++ eliminationBlock ++ fullSetupBlock ++ pivotSetupBlock ++
      pivotCopyBlock)
    (post := pivotSearchBlock ++ leafBlock)
  · simp [listingProgram, List.append_assoc]
  · simp only [fullSearchAt, pivotCopyAt, pivotSetupAt, fullSetupAt, eliminationAt, firstSetupAt,
      len_firstSetup, len_elimination, len_fullSetup, len_pivotSetup, len_pivotCopy,
      List.length_append, Nat.zero_add]

/-- The instructions of the pivot search start at its entry label. -/
theorem pivotSearch_placed : Placed listingProgram pivotSearchAt pivotSearchBlock := by
  apply place
    (pre := firstSetupBlock ++ eliminationBlock ++ fullSetupBlock ++ pivotSetupBlock ++
      pivotCopyBlock ++ fullSearchBlock)
    (post := leafBlock)
  · simp [listingProgram, List.append_assoc]
  · simp only [pivotSearchAt, fullSearchAt, pivotCopyAt, pivotSetupAt, fullSetupAt, eliminationAt,
      firstSetupAt, len_firstSetup, len_elimination, len_fullSetup, len_pivotSetup, len_pivotCopy,
      len_fullSearch, List.length_append, Nat.zero_add]

end HadamardCount.Listing.Machine.Code
