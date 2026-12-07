/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.LeafAllowance
public import HadamardCount.Listing.Meter.Resources
public import HadamardCount.Listing.Meter.Accounting

/-!
# The metered full search and pivot search

`fullSearchRows` is the full search with its meter: the depth-first search over all rows of
`G`, recording its output state, work and peak space. `fullSearchRows_output`,
`fullSearchRows_time` and `fullSearchRows_space` identify these with `outputs`, `bitTime`
and `storageBits`. `pivotSearchRows` is the pivot search with its meter: the same search
over the pivot Gram matrix `G[I,I]`. The meter applies `leafTime` and `leafSpace` to
every tested leaf. These charges include an allowance for writing the output matrix.
At an accepted leaf, `write` applies the output function to update the output state.
The resulting state agrees with `Plan.listTo` (`pivotSearchRows_erases`, `pivotStream_eq`).
The meter uses the same charges `pivotCharge` and `spacePivot` for every output function.
`pivotCharge_le` and `spacePivot_le` bound these charges using the full search on
`G[I,I]` and the leaf allowance. Lists of outputs appear only in the proofs.
-/

public section


namespace HadamardCount.Listing.Output
open Instructions

/-- Metered full depth-first search over all `m` rows of `G`, recording output state, work,
and peak stack space. -/
@[expose] def fullSearchRows {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : MeteredSearch σ :=
  let E := clippedBound D B G
  meteredSearch ((radix E)^n) (prefixTestPasses E n D G)
    (fun p a => emit (compositionMatrix E m n p) a)
    (charge m n D) (stackFrameWords m n D) m [] s

/-- The output state of the metered full search is the right fold of `outputs` with the
output function: the meter does not change the output. -/
theorem fullSearchRows_output {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (fullSearchRows n D B G emit s).outputState = (outputs n D B G).foldr emit s := by
  rw [← listTo_foldr]
  simp only [fullSearchRows,meteredSearch_output,prefixTestPasses_eq,compositionMatrix_eq,listTo]

theorem fullSearchRows_time {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    setupWork m n (gramBits G) (boundBits B) + (wordBits m n (gramBits G)+1)^2 *
        (fullSearchRows n D B G emit s).spent = bitTime n D B G := by
  simp only [fullSearchRows,meteredSearch_work,bitTime]

theorem fullSearchRows_space {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    boundBits B + (wordBits m n (gramBits G)+1)*(10+(fullSearchRows n D B G emit s).high) =
      storageBits n D B G := by simp only [fullSearchRows,meteredSearch_peak,storageBits]

/-- Leaf-stage accumulator holding the output state, cumulative leaf bit time, and peak leaf
bit space. -/
structure Charges (σ : Type) where
  /-- Current output state after visiting processed leaves. -/
  outputState : σ
  /-- Cumulative leaf bit time charged across tested leaves. -/
  spent : ℕ
  /-- Peak leaf bit space charged across tested leaves. -/
  high : ℕ

/-- Run the leaf check on pivot matrix `Q` and pass an accepted realization to `emit`. -/
@[expose] def write {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (Q : ZMat P.r n) (v : σ) : σ :=
  (Leaf.checked P D E G Q).elim v (fun A => emit A v)

/-- Apply `write` to `Q` while adding `Leaf.leafTime` and updating the peak `Leaf.leafSpace`. -/
@[expose] def meteredWrite {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (Q : ZMat P.r n) (v : Charges σ) :
      Charges σ :=
  ⟨write P D E G emit Q v.outputState,
    Leaf.leafTime P D E (gramBits G) bc Q + v.spent,
    max (Leaf.leafSpace P D E (gramBits G) bc Q) v.high⟩

/-- Metered depth-first search over the pivot Gram submatrix `G[P.row, P.row]`, applying
`meteredWrite` at each leaf. -/
@[expose] def pivotSearchRows {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : MeteredSearch (Charges σ) :=
  fullSearchRows n D (some E) (G.submatrix P.row P.row) (meteredWrite P D E bc G emit) ⟨s,0,0⟩

/-- Unmetered pivot search streaming accepted realizations into `emit`. -/
@[expose] def pivotStream {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) : σ :=
  compositionListTo n D (some E) (G.submatrix P.row P.row) (write P D E G emit) s

theorem pivotStream_eq {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    pivotStream P D E G emit s = P.listTo D (some E) G emit s := by
  unfold pivotStream Plan.listTo
  congr 1
  funext Q a
  simp only [write,Leaf.checked_eq]

private theorem fold_projection {α β γ : Type} (f : α → β → β) (g : α → γ → γ)
    (F : β → γ) (h : ∀ x y, F (f x y) = g x (F y)) (l : List α) (s : β) :
    F (l.foldr f s) = l.foldr g (F s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons,h,ih]

theorem pivotSearchRows_erases {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (pivotSearchRows P D E bc G emit s).outputState.outputState = pivotStream P D E G emit s := by
  simp only [pivotSearchRows,fullSearchRows_output,pivotStream,compositionListTo_eq,listTo_foldr]
  exact fold_projection _ _ Charges.outputState (fun _ _ => rfl) _ _

private theorem leaf_fold_cost {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (qs : List (ZMat P.r n)) (s : Charges σ) :
    (qs.foldr (meteredWrite P D E bc G emit) s).spent =
      (qs.map (Leaf.leafTime P D E (gramBits G) bc)).sum + s.spent := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [meteredWrite,ih,Nat.add_assoc]

private theorem leaf_fold_peak {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (qs : List (ZMat P.r n)) (s :
      Charges σ) (b : ℕ)
    (hq : ∀ q ∈ qs, Leaf.leafSpace P D E (gramBits G) bc q ≤ b) (hs : s.high ≤ b) :
    (qs.foldr (meteredWrite P D E bc G emit) s).high ≤ b := by
  induction qs with
  | nil => exact hs
  | cons q qs ih =>
    change max _ _ ≤ b; apply max_le (hq q (by simp))
    exact ih (fun q h => hq q (List.mem_cons_of_mem _ h))

private theorem sum_map_le {α : Type} (f : α → ℕ) (qs : List α) (b : ℕ) (h : ∀ q ∈ qs,
    f q ≤ b) :
    (qs.map f).sum ≤ b*qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simpa [Nat.mul_succ,Nat.add_comm] using Nat.add_le_add (h q (by simp))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem outputs_length_le_bitTime {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ)
    (G : ZMat m m) :
    (outputs n D B G).length ≤ bitTime n D B G := by
  let E := clippedBound D B G
  let q := (radix E)^n
  let ok := good E n D G
  have h := leaves_length_le_work q ok (charge m n D) m [] (fun p _ => by unfold charge; omega)
  have h1 : 1 ≤ (wordBits m n (gramBits G)+1)^2 := Nat.one_le_pow _ _ (by omega)
  unfold bitTime; dsimp only; rw [prefixTestPasses_eq]
  change (outputs n D B G).length ≤ _ + _ * work q ok _ m []
  rw [outputs,List.length_map]; apply h.trans
  exact (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_add_left _ _)

/-- Total metered bit time of the pivot search, independent of the output function. -/
@[expose] def pivotCharge {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m) : ℕ :=
  let J := G.submatrix P.row P.row
  let t := pivotSearchRows (n := n) P D E bc G (fun _ _ => ()) ()
  setupWork P.r n (gramBits J) (boundBits (some E)) + (wordBits P.r n (gramBits J)+1)^2*t.spent +
    t.outputState.spent

/-- Peak metered bit space of the pivot search, independent of the output function. -/
@[expose] def spacePivot {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m) : ℕ :=
  let J := G.submatrix P.row P.row
  let t := pivotSearchRows (n := n) P D E bc G (fun _ _ => ()) ()
  boundBits (some E) + (wordBits P.r n (gramBits J)+1)*(10+t.high) + t.outputState.high

/-- For every output function, the pivot search has the same metered time `pivotCharge`.
The charge covers setup, search and the leaf allowance for the test and output write. -/
theorem pivotSearchRows_time {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    let J := G.submatrix P.row P.row
    let o := pivotSearchRows P D E bc G emit s
    setupWork P.r n (gramBits J) (boundBits (some E)) + (wordBits P.r n (gramBits J)+1)^2*o.spent +
      o.outputState.spent = pivotCharge (n := n) P D E bc G := by
  simp only [pivotCharge,pivotSearchRows,fullSearchRows_time,fullSearchRows_output,leaf_fold_cost]

theorem pivotSearchRows_space {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    let J := G.submatrix P.row P.row
    let o := pivotSearchRows P D E bc G emit s
    boundBits (some E) + (wordBits P.r n (gramBits J)+1)*(10+o.high)+o.outputState.high =
      spacePivot (n := n) P D E bc G := by
  simp only [spacePivot,pivotSearchRows,fullSearchRows_space,fullSearchRows_output]
  congr 1
  let g (Q : ZMat P.r n) (u : ℕ) := max (Leaf.leafSpace P D E (gramBits G) bc Q) u
  let qs := outputs n D (some E) (G.submatrix P.row P.row)
  exact (fold_projection (meteredWrite P D E bc G emit) g Charges.high
    (fun _ _ => rfl) qs ⟨s,0,0⟩).trans
    (fold_projection (meteredWrite P D E bc G (fun _ _ => ())) g Charges.high
      (fun _ _ => rfl) qs ⟨(),0,0⟩).symm

theorem pivotCharge_le {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    (hr : P.r ≤ n) :
    pivotCharge (n := n) P D E bc G ≤ (1+Leaf.leafTimePoly m n (gramBits G) bc)*
      bitTime n D (some E) (G.submatrix P.row P.row) := by
  let J := G.submatrix P.row P.row
  let b := Leaf.leafTimePoly m n (gramBits G) bc
  unfold pivotCharge pivotSearchRows
  simp only [fullSearchRows_time,fullSearchRows_output,leaf_fold_cost,Nat.add_zero]
  rw [Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add_left
  exact (sum_map_le _ _ b (fun q _ => Leaf.leafTime_le P D E _ bc q hr)).trans
      (Nat.mul_le_mul_left b (outputs_length_le_bitTime n D (some E) J))

theorem spacePivot_le {m n : ℕ} (P : Plan m) (D : Alphabet) (E bc : ℕ) (G : ZMat m m)
    (hr : P.r ≤ n) :
    spacePivot (n := n) P D E bc G ≤ storageBits n D (some E) (G.submatrix P.row P.row) +
      Leaf.leafSpacePoly m n (gramBits G) bc := by
  unfold spacePivot pivotSearchRows; simp only [fullSearchRows_space,fullSearchRows_output]
  apply Nat.add_le_add_left
  exact leaf_fold_peak _ _ _ _ _ _ _ _ _ (fun q _ => Leaf.leafSpace_le P D E _ bc q hr)
    (Nat.zero_le _)

end HadamardCount.Listing.Output
