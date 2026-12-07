/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.FunctionalSearch
public import HadamardCount.Listing.Program.Setup
public import HadamardCount.Listing.Program.ListingElimination
public import HadamardCount.Listing.Meter.MeteredListing

/-!
# The functional model of the listing program

`program` is the functional model used in the refinement proof for Theorem 5.1.
`listingProgram` is the machine witness. The setup of `program` forms the clipped entry
bound `E`. If a diagonal entry of `G` is negative, `program` stops with no output.
Otherwise Bareiss elimination looks for a certified pivot plan. Without one, the program
runs the full search `fullSearch`, the depth-first search with the row scan over all rows
of `G`. With a plan, it copies the pivot Gram matrix `G[I,I]` into a dense row-major array
and runs the pivot search `pivotSearch` over the pivot rows, with the leaf check at each
leaf. Each search repeats the setup on its Gram matrix with `E` as a finite entry bound.
`Outcome` records the output state, the time in bit operations and the space in bits.
`program_correct` shows that the program outputs each matrix of `boundedRealizations D B G`
exactly once and nothing else, and `program_fold` that with any output function the final
output state is the right fold of that list.
-/

public section

namespace HadamardCount.Listing
open Instructions

/-- Outcome of a listing computation: final output state, time in bit operations, and peak space
in bits. -/
structure Outcome (σ : Type) where
  /-- Final output state produced by the listing computation. -/
  outputState : σ
  /-- Total time charged in bit operations. -/
  time : ℕ
  /-- Peak working space charged in bits. -/
  space : ℕ


private theorem one_le_setupFactor (n : ℕ) : 1 ≤ Search.workFactor n := by
  unfold Search.workFactor; omega
private theorem one_le_leafFactor (n : ℕ) : 1 ≤ Search.spaceFactor n := by
  unfold Search.spaceFactor; omega

/-- The full search: the setup on `G`, then the depth-first search over all rows with the row
scan at the clipped entry bound. Its time and space include the setup; the space counts
the matrix being output, not what the output function keeps. -/
@[expose] def fullSearch {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : Outcome σ :=
  let u := Setup.prepare n D B G
  let W := wordBits m n (Nat.clog 2 (2+u.maxEntry))
  let z := Search.rows u.radius n D G emit s
  ⟨z.outputState,u.spent+(W+1)^2*z.spent,u.space+(W+1)*(10+z.high)⟩

theorem fullSearch_output {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (fullSearch n D B G emit s).outputState =
      (Output.fullSearchRows n D B G emit s).outputState := by
  simp only [fullSearch, Setup.prepare_radius, Search.rows_output, Output.fullSearchRows,
    meteredSearch_output]

theorem fullSearch_time {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (fullSearch n D B G emit s).time ≤
      (Setup.prepare n D B G).spent + Search.workFactor n * bitTime n D B G := by
  let E := clippedBound D B G
  let W := wordBits m n (gramBits G)+1
  let qr := work ((radix E)^n) (prefixTestPasses E n D G) (charge m n D) m []
  have hz := Search.rows_work_le E n D G emit s
  have hbit : W^2*qr ≤ bitTime n D B G := Nat.le_add_left _ _
  simp only [fullSearch,Setup.prepare_maxEntry,Setup.prepare_radius]
  apply Nat.add_le_add_left
  calc _ ≤ W^2*(Search.workFactor n*qr) := Nat.mul_le_mul_left _ hz
       _ = Search.workFactor n*(W^2*qr) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ hbit

theorem fullSearch_space {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (fullSearch n D B G emit s).space ≤
      (Setup.prepare n D B G).space + Search.spaceFactor n * storageBits n D B G := by
  let E := clippedBound D B G
  let W := wordBits m n (gramBits G)+1
  let qr := peak ((radix E)^n) (prefixTestPasses E n D G) (stackFrameWords m n D) m []
  have hz := Search.rows_peak_le E n D G emit s
  have hbit : W*(10+qr)≤storageBits n D B G := Nat.le_add_left _ _
  have h1 : 1≤Search.spaceFactor n := one_le_leafFactor n
  have h10 : 10≤Search.spaceFactor n*10 := Nat.le_mul_of_pos_left _ h1
  simp only [fullSearch,Setup.prepare_maxEntry,Setup.prepare_radius]
  apply Nat.add_le_add_left
  calc _ ≤ W*(Search.spaceFactor n*(10+qr)) := by
            apply Nat.mul_le_mul_left; rw [Nat.mul_add]; exact Nat.add_le_add h10 hz
       _ = Search.spaceFactor n*(W*(10+qr)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ hbit

/-- The pivot Gram matrix `G[I,I]` copied into a row-major array of `r^2` cells. -/
@[expose] def packedPivotGram {m : ℕ} (P : Plan m) (G : ZMat m m) : Vector ℤ (P.r*P.r) :=
  Vector.ofFn (fun k =>
    let ij := finProdFinEquiv.symm k
    G (P.row ij.1) (P.row ij.2))

/-- Read a packed array at local row and column indices. -/
@[expose] def packedPivotMatrix {r : ℕ} (cells : Vector ℤ (r*r)) : ZMat r r :=
  fun i j =>
    let offset := finProdFinEquiv (i,j)
    cells[offset.val]'offset.isLt

theorem packedPivotGram_eq {m : ℕ} (P : Plan m) (G : ZMat m m) :
    packedPivotMatrix (packedPivotGram P G) = G.submatrix P.row P.row := by
  funext i j
  simp only [packedPivotMatrix, packedPivotGram, Vector.getElem_ofFn, Fin.eta,
    Equiv.symm_apply_apply, Matrix.submatrix_apply]

/-- The time charge of the copy at the width `W` of the input: `16 r^2 + 8r + 32` word
instructions at `(W+1)^2` each, for the allocation, the loop, the two reads of pivot indices,
and one addressed load and store per cell. -/
@[expose] def pivotCopyTime (r W : ℕ) := (16*r*r+8*r+32)*(W+1)^2

/-- The space of the copy: the `r^2` cells and twelve words for the array header, the loop
and the addresses, at `W+1` bits each. -/
@[expose] def pivotCopySpace (r W : ℕ) := (r*r+12)*(W+1)

/-- The pivot search: copy the pivot Gram matrix, run the full search on it with `E` as a
finite entry bound, and pass each leaf through the leaf check with its charges. -/
@[expose] def pivotSearch {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : Outcome σ :=
  let W := wordBits m n b
  let cells := packedPivotGram P G
  let J := packedPivotMatrix cells
  let t := fullSearch n D (some E) J (Output.meteredWrite P D E bc G emit) ⟨s,0,0⟩
  ⟨t.outputState.outputState,pivotCopyTime P.r W+(t.time+t.outputState.spent),
    pivotCopySpace P.r W+(t.space+t.outputState.high)⟩

theorem pivotSearch_output {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (pivotSearch P D E b bc G emit s).outputState = P.listTo D (some E) G emit s := by
  change (fullSearch n D (some E) (packedPivotMatrix (packedPivotGram P G))
    (Output.meteredWrite P D E bc G emit) (⟨s,0,0⟩ : Output.Charges σ)).outputState.outputState = _
  rw [packedPivotGram_eq,fullSearch_output]
  exact (Output.pivotSearchRows_erases P D E bc G emit s).trans
    (Output.pivotStream_eq P D E G emit s)

theorem pivotSearch_time {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (pivotSearch P D E b bc G emit s).time ≤ (pivotCopyTime P.r (wordBits m n b) +
      (Setup.prepare n D (some E) (G.submatrix P.row P.row)).spent) +
      Search.workFactor n*Output.pivotCharge (n:=n) P D E bc G := by
  let J := G.submatrix P.row P.row
  let cb := Output.meteredWrite P D E bc G emit
  let v : Output.Charges σ := ⟨s,0,0⟩
  let x := fullSearch n D (some E) J cb v
  let y := Output.fullSearchRows n D (some E) J cb v
  have ht : x.time≤_ := fullSearch_time n D (some E) J cb v
  have ho : x.outputState=y.outputState := fullSearch_output n D (some E) J cb v
  have he := Output.pivotSearchRows_time P D E bc G emit s
  simp only [Output.pivotSearchRows,Output.fullSearchRows_time] at he
  change bitTime n D (some E) J + y.outputState.spent = _ at he
  simp only [pivotSearch, packedPivotGram_eq]
  change pivotCopyTime P.r (wordBits m n b)+(x.time+x.outputState.spent) ≤
    pivotCopyTime P.r (wordBits m n b)+(Setup.prepare n D (some E) J).spent+
      Search.workFactor n*Output.pivotCharge (n:=n) P D E bc G
  rw [ho,←he,Nat.mul_add]
  have hx : y.outputState.spent ≤ Search.workFactor n * y.outputState.spent :=
    Nat.le_mul_of_pos_left _ (one_le_setupFactor n)
  omega

theorem pivotSearch_space {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (pivotSearch P D E b bc G emit s).space ≤ (pivotCopySpace P.r (wordBits m n b) +
      (Setup.prepare n D (some E) (G.submatrix P.row P.row)).space) +
      Search.spaceFactor n*Output.spacePivot (n:=n) P D E bc G := by
  let J := G.submatrix P.row P.row
  let cb := Output.meteredWrite P D E bc G emit
  let v : Output.Charges σ := ⟨s,0,0⟩
  let x := fullSearch n D (some E) J cb v
  let y := Output.fullSearchRows n D (some E) J cb v
  have ht : x.space≤_ := fullSearch_space n D (some E) J cb v
  have ho : x.outputState=y.outputState := fullSearch_output n D (some E) J cb v
  have he := Output.pivotSearchRows_space P D E bc G emit s
  simp only [Output.pivotSearchRows,Output.fullSearchRows_space] at he
  change storageBits n D (some E) J + y.outputState.high = _ at he
  simp only [pivotSearch, packedPivotGram_eq]
  change pivotCopySpace P.r (wordBits m n b)+(x.space+x.outputState.high) ≤
    pivotCopySpace P.r (wordBits m n b)+(Setup.prepare n D (some E) J).space+
      Search.spaceFactor n*Output.spacePivot (n:=n) P D E bc G
  rw [ho,←he,Nat.mul_add]
  have hx : y.outputState.high ≤ Search.spaceFactor n * y.outputState.high :=
    Nat.le_mul_of_pos_left _ (one_le_leafFactor n)
  omega

/-- The functional model used in the refinement proof for Theorem 5.1. The first setup
clips the input entry bound, and both searches use the clipped bound. The copy of the
pivot Gram matrix uses the input word width. -/
@[expose] def program {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : Outcome σ :=
  let u := Setup.prepare n D B G
  let b := Nat.clog 2 (2+u.maxEntry)
  if u.nonneg then
    let z := Elimination.certifiedPlanAtBits n b G
    let w := match z.plan with
      | none => fullSearch n D (some u.radius) G emit s
      | some P => pivotSearch P D u.radius b (Elimination.coeffBits m n b) G emit s
    ⟨w.outputState,u.spent+z.bitTime+w.time,u.space+z.storage+w.space⟩
  else ⟨s,u.spent,u.space⟩

theorem program_eq {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : program n D B G emit s =
    let u := Setup.prepare n D B G
    let z := Elimination.certifiedPlan n G
    if nonnegative G then
      let w := match z.plan with
        | none => fullSearch n D (some (clippedBound D B G)) G emit s
        | some P => pivotSearch P D (clippedBound D B G) (gramBits G)
            (Elimination.coeffBits m n (gramBits G)) G emit s
      ⟨w.outputState,u.spent+z.bitTime+w.time,u.space+z.storage+w.space⟩
    else ⟨s,u.spent,u.space⟩ := by
  simp only [program,Setup.prepare_maxEntry,Setup.prepare_nonneg,
    Setup.prepare_radius,
    Elimination.certifiedPlan_eq,gramBits]

/-- With any output function, the final output state is the right fold of the list that
`List.cons` collects, even when the updates do not commute. That list holds the matrices in
reverse output order, since `List.cons` prepends. The program holds only the current output
state. -/
theorem program_fold {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (program n D B G emit s).outputState =
      (program n D B G List.cons []).outputState.foldr emit s := by
  simp only [program_eq]
  by_cases hd : nonnegative G=true
  · simp only [hd,ite_true]
    cases hP : (Elimination.certifiedPlan n G).plan with
    | none => simp only [fullSearch_output,Output.fullSearchRows_output,List.foldr_cons_nil]
    | some P => simp only [pivotSearch_output,Plan.listTo_fold,List.foldr_cons_nil]
  · simp [ite_eq_right hd]

theorem program_correct {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (program n D B G List.cons []).outputState.Nodup ∧
    ∀ A : ZMat m n,
      A ∈ (program n D B G List.cons []).outputState ↔ A ∈ boundedRealizations D B G := by
  simp only [program_eq]
  by_cases hd : nonnegative G = true
  · rw [ite_eq_left hd]
    cases hP : (Elimination.certifiedPlan n G).plan with
    | none =>
      simp only [fullSearch_output,Output.fullSearchRows_output,List.foldr_cons_nil]
      simpa only [boundedRealizations_clip] using
        all_outputs_correct n D (some (clippedBound D B G)) G
    | some P =>
      simp only [pivotSearch_output]
      simpa only [boundedRealizations_clip] using
        Plan.listTo_correct (P := P) D (some (clippedBound D B G)) G
          (Elimination.certifiedPlan_sound hP)
  · rw [ite_eq_right hd]
    exact ⟨List.nodup_nil,fun A => iff_of_false (List.not_mem_nil)
      (no_realization_of_negative D B G hd A)⟩

end HadamardCount.Listing
