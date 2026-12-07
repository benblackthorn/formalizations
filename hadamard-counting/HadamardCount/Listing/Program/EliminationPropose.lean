/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationCore

/-!
# Bareiss elimination computes a pivot plan

`select` runs fraction-free Bareiss condensation on `G`. It visits the diagonal in order,
skips a zero pivot, appends a positive one to the pivot rows and condenses the table by the
exact quotient, and fails on a negative pivot. `propose` then loads the augmented block
`[G[I,I] | G[I,·]]` of the pivot rows `I` and runs Gauss-Jordan elimination on it
(`gaussJordanStep`), which leaves the denominator and the coefficient table of the pivot plan
in `BareissRun`. A step fails on a bad index or pivot, on the bound on the number of pivot
rows or on a word, on an inexact division, or when the fuel runs out. `proposeAndCertify`
adds the certificate check `certify`.
-/

public section


namespace HadamardCount.Listing.Elimination
/-- Test a decidable proposition `P` for two units of fuel, failing if `P` is false. -/
@[expose] def checkP (P : Prop) [Decidable P] : FuelM (PLift P) :=
  instr 2 (fun _ => if h : P then some ⟨h⟩ else none)

/-- Intermediate state of Bareiss condensation: minor table, previous pivot, and pivot rows. -/
structure Schur (m b : ℕ) where
  /-- Current `m × m` table of bordered minors. -/
  table : Grid m b
  /-- Previous positive pivot value used as the exact divisor. -/
  prev : Word b
  /-- Selected pivot row indices so far. -/
  pivots : Array (Fin m)

/-- Process diagonal index `k` of Bareiss condensation: skip a zero pivot, condense on a
positive pivot, and fail on a negative pivot. -/
@[expose] def selectOne {m b : ℕ} (n k : ℕ) (s : Schur m b) : FuelM (Schur m b) := do
  let hk ← checkP (k<m)
  let p ← s.table.read k k
  let sign ← instr 4 (fun _ => some (compare p.val 0))
  match sign with
  | .lt => fail
  | .eq => pure s
  | .gt =>
    let _ ← checkP (s.pivots.size < n ∧ s.pivots.size < m)
    let xs ← instr (s.pivots.size+4) (fun _ => some (s.pivots.push ⟨k,hk.down⟩))
    let A ← grid m m (fun i j => do
      let x ← s.table.read i j
      let a ← s.table.read i k
      let c ← s.table.read k j
      quotient p x a c s.prev)
    pure ⟨A,p,xs⟩

/-- Run Bareiss condensation across all `m` diagonal entries of `G` and return the pivot rows. -/
@[expose] def select {m b : ℕ} (n : ℕ) (G : ZMat m m) : FuelM (Array (Fin m)) := do
  let A ← grid m m (inputWord G)
  let S ← loop (selectOne n) m (⟨A,Word.one b,#[]⟩ : Schur m b)
  pure S.pivots

/-- Compute one Gauss-Jordan entry, charging the index tests, reads and exact quotient. -/
@[expose] def gaussJordanCell {m b : ℕ} (p : Word b) (u : Grid m b × Word b) (k i j : ℕ) :
    FuelM (Word b) := do
  let tag ← instr 3 (fun _ => some (decide (i=k),decide (j=k)))
  if tag.1 then u.1.read i j
  else if tag.2 then pure (Word.zero b)
  else
    let x ← u.1.read i j
    let a ← u.1.read i k
    let c ← u.1.read k j
    quotient p x a c u.2

/-- Perform the `k`-th fraction-free Gauss-Jordan step on the `r × (r + m)` augmented grid. -/
@[expose] def gaussJordanStep {m b : ℕ} (r k : ℕ) (u : Grid m b × Word b) :
    FuelM (Grid m b × Word b) := do
  let p ← u.1.read k k
  let _ ← checkP (0 < p.val)
  let A ← grid (m:=m) (b:=b) r (r+m) (gaussJordanCell p u k)
  pure (A,p)

/-- The result of Bareiss elimination: the pivot rows, the denominator and the coefficient
table, stored as dense arrays, so that a pivot row, the denominator or a coefficient is read
in one, one or at most five word instructions. `BareissRun.plan` reads the pivot plan from
these words and does not run the elimination again. -/
structure BareissRun (m b : ℕ) where
  /-- Selected pivot row indices. -/
  rows : Array (Fin m)
  short : rows.size ≤ m
  /-- Common positive denominator of the pivot plan. -/
  den : Word b
  /-- Row-major vector of the `m * rows.size` plan numerators. -/
  coeff : Vector (Word b) (m*rows.size)

/-- Read the `Plan m` encoded by the stored rows, denominator, and coefficients of `A`. -/
@[expose] def BareissRun.plan {m b : ℕ} (A : BareissRun m b) : Plan m where
  r := A.rows.size
  row i := A.rows[i.val]'i.isLt
  den := A.den.val
  coeff i a := (A.coeff.get (finProdFinEquiv (i, a))).val

theorem BareissRun.width {m b : ℕ} (A : BareissRun m b) :
    A.plan.den.natAbs ≤ 2^b ∧ ∀ i j, (A.plan.coeff i j).natAbs ≤ 2^b :=
  ⟨A.den.property,fun i j => A.coeff[finProdFinEquiv (i,j)].property⟩

end HadamardCount.Listing.Elimination

namespace HadamardCount.Listing.Bareiss
open Elimination

namespace GaussJordan

/-- Load one word of the augmented block `[G[I,I] | G[I,·]]`. -/
@[expose] def initialWord {m b : ℕ} (G : ZMat m m) (rows : Array (Fin m)) (i j : ℕ) :
    FuelM (Word b) := do
  let ri ← getRow rows i
  let col ← instr 4 (fun _ => some (decide (j<rows.size),j-rows.size))
  if col.1 then
    let rj ← getRow rows j
    inputWord G ri.val rj.val
  else inputWord G ri.val col.2

/-- Read one coefficient by its offset in the transposed right block. -/
@[expose] def finalWord {m b : ℕ} (X : Grid m b) (r off : ℕ) : FuelM (Word b) := do
  let ij ← instr 4 (fun _ => some (off/r,off%r))
  let col ← instr 1 (fun _ => some (r+ij.1))
  X.read ij.2 col

end GaussJordan

/-- From the chosen pivot rows, load the augmented block `[G[I,I] | G[I,·]]`, run Gauss-Jordan
elimination, and read the denominator and the coefficients. `propose_eq_bind_fromRows`
shows that this is, by definition, the part of `propose` after the choice of the pivot
rows. -/
@[expose] def proposeFromRows {m : ℕ} (b n : ℕ) (G : ZMat m m) (rows : Array (Fin m)) :
    FuelM (BareissRun m b) := do
  let hr ← checkP (rows.size≤m ∧ rows.size≤n)
  let r := rows.size
  let A ← grid (m:=m) (b:=b) r (r+m) (GaussJordan.initialWord G rows)
  let Y ← loop (gaussJordanStep r) r (A,Word.one b)
  let coeff ← fill (GaussJordan.finalWord Y.1 r) (m*r)
  pure ⟨rows,hr.down.1,Y.2,coeff⟩

end HadamardCount.Listing.Bareiss

namespace HadamardCount.Listing.Elimination

/-- Select pivot rows of `G` by Bareiss condensation and compute the candidate `BareissRun`
via Gauss-Jordan elimination. -/
@[expose] def propose {m : ℕ} (b n : ℕ) (G : ZMat m m) : FuelM (BareissRun m b) :=
  select (b:=b) n G >>= Bareiss.proposeFromRows b n G

end HadamardCount.Listing.Elimination
