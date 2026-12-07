/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Cramer
public import HadamardCount.Listing.Program.PivotSearch
public import HadamardCount.Listing.Machine.Code.ProgramCode
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Statements about the program of the proof of Theorem 5.1 and its functional model

The proof of Theorem 5.1 uses a program for the machine of Section 5 that carries out Lean's
functional model `program` of the listing algorithm step by step. These definitions state the
method results for the functional model and the assertions about `listingProgram`. This module
is separate from the standalone Challenge.

* `RowScanOrder`: the row scan of the functional model lists each row `x ∈ (ℤ ∩ [-E, E])ⁿ`
  with `‖x‖² = q` exactly once, in decreasing lexicographic order of `(x_{n-1}, …, x_0)`.
* `RealizablePlan`: for every integer matrix `G` that is positive semidefinite of rank at
  most `n`, the pivot plan of the functional model passes the certificate check, has
  `rank G` pivot rows, the denominator `det G[I, I]` and the Cramer numerators, satisfies
  `δ_I A = C A_I` for every `A` with `A Aᵀ = G`, and the functional model then runs the
  pivot search with it.
* `Refines R`: on every input the machine program `R` halts and outputs as records, in the
  same order, the matrices that `program` outputs; its time plus `3 (b_B + 1)² [B < ∞]` and
  its space are at most the time and the space that the meter of `program` charges.
* `ListingTimePolynomial`: the degree, value at one and explicit run bound of the time
  polynomial for `listingProgram`.
* `ListingRowScan`: the row scan of `listingProgram` lists the rows of the target squared
  norm in order and restores the caller's state.
* `ListingPivotPlan L`: on a positive semidefinite input of rank at most `n`,
  `listingProgram` accepts the plan, starts the pivot search with the plan in `L`, and
  writes each realization allowed by the input alphabet and entry bound exactly once.
-/

public section

namespace HadamardCount.Listing

open Machine
open scoped Function

/-- The rows the functional row scan outputs, in the order it outputs them: started with the
code `0`, `n` coordinates to fix and the target squared norm `q`, it outputs each row by its
radix code `w`, the row whose coordinate `j` is `decodeRow E n w j`. -/
@[expose]
def scannedRows (E n : ℕ) (q : ℤ) : List (Fin n → ℤ) :=
  ((Search.scanRow E (fun w l => decodeRow E n w :: l) n 0 q []).outputState).reverse

/-- The row-scan result of Section 5 for the functional model: the row scan lists each row
`x ∈ (ℤ ∩ [-E, E])ⁿ` with `‖x‖² = q` exactly once, in decreasing lexicographic order of
`(x_{n-1}, …, x_0)`. -/
@[expose]
def RowScanOrder : Prop :=
  ∀ (E n : ℕ) (q : ℤ),
    (∀ x : Fin n → ℤ, x ∈ scannedRows E n q ↔
      (∀ j, -(E : ℤ) ≤ x j ∧ x j ≤ E) ∧ ∑ j, x j ^ 2 = q) ∧
    (scannedRows E n q).Pairwise fun x y => (List.ofFn y).reverse < (List.ofFn x).reverse

/-- The pivot-plan result of Section 5 for the functional model: for every integer `t × t`
matrix `G` that is positive semidefinite of rank at most `n`, Bareiss elimination gives a
pivot plan `P` that passes the certificate check (`Plan.Certified`), has `rank G` pivot rows
`I`, the denominator `δ_I = det G[I, I]` and the numerators `C_ia`, the determinant of
`G[I, I]` with column `a` replaced by `G[I, i]`; `δ_I A = C A_I` for every `A` with
`A Aᵀ = G`; and the functional model then runs the pivot search with `P`. -/
@[expose]
def RealizablePlan : Prop :=
  ∀ (t n : ℕ) (G : ZMat t t), ((Int.castRingHom ℝ).mapMatrix G).PosSemidef →
    ((Int.castRingHom ℝ).mapMatrix G).rank ≤ n →
    ∃ P : Plan t, (Elimination.certifiedPlan n G).plan = some P ∧ P.Certified n G ∧
      P.r = ((Int.castRingHom ℝ).mapMatrix G).rank ∧ P.den = (G.submatrix P.row P.row).det ∧
      (∀ i a, P.coeff i a = Bareiss.cramerCoeff G P.row i a) ∧
      (∀ A : ZMat t n, rowGram A = G → P.den • A = P.coeff * A.submatrix P.row id) ∧
      ∀ (D : Alphabet) (B : Option ℕ) {σ : Type} (output : ZMat t n → σ → σ) (s : σ),
        program n D B G output s = withPlan P D B G output s

/-- The machine program `R` carries out the functional model: on every input it halts and
outputs as records, in the same order, the matrices that `program` outputs (its list
`outputState` holds them newest first); its time plus `3 (b_B + 1)² [B < ∞]` is at most the
time the meter of `program` charges, and its space at most the space the meter charges. -/
@[expose]
def Refines (R : Machine.Program) : Prop :=
  ∀ (t n : ℕ) (G : ZMat t t) (D : Alphabet) (B : Option ℕ),
    ∃ k, HaltsAt R (inputArray n D B G) k ∧
      records R (inputArray n D B G) k =
        ((program n D B G List.cons []).outputState.map rowMajor).reverse ∧
      time R (inputArray n D B G) k + 3 * boundTerm B ≤ (program n D B G List.cons []).time ∧
      peakSpace R (inputArray n D B G) (inputSize t) k ≤ (program n D B G List.cons []).space

/-- The time and space polynomials required by Theorem 5.1 for a fixed program. -/
@[expose]
def ListingTheoremFor (R : Machine.Program) : Prop :=
  ∃ (Ptime Pspace : MvPolynomial (Fin 3) ℕ),
    ListsEachRealizationOnce R ∧ SpaceBound R Pspace ∧ PerRowCapTimeBound R Ptime ∧
      FiniteAlphabetTimeBound R Ptime ∧ TraceTimeBound R Ptime ∧ ExplicitTimeBound R Ptime

/-- The time polynomial for the explicit bound on `listingProgram` evaluates to `f`
at each input size. Its total degree is at most 24 and its value at (1, 1, 1) is
15629016235066367666187, less than 2^74. -/
@[expose]
def ListingTimePolynomial (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℕ,
    P.totalDegree ≤ 24 ∧ MvPolynomial.eval ![1, 1, 1] P = 15629016235066367666187 ∧
      MvPolynomial.eval ![1, 1, 1] P < 2 ^ 74 ∧
      (∀ x y z, MvPolynomial.eval ![x, y, z] P = f x y z) ∧ ExplicitTimeBound listingProgram P

/-- Where a machine program keeps a pivot plan: the number `search` of the instruction at
which its pivot search starts, the registers `rank` and `den` that hold `r` and `δ_I`, and the
registers `rows` and `coeff` that hold the addresses of the pivot rows `i_1, …, i_r`, one cell
each, and of the numerators, row by row, `C_ia` at `a + r i` from the start. -/
structure PlanCells where
  /-- Instruction index at which the pivot search begins. -/
  search : ℕ
  /-- Register holding the pivot rank `r`. -/
  rank : ℕ
  /-- Register holding the common denominator `δ_I`. -/
  den : ℕ
  /-- Register holding the base address of the pivot row indices. -/
  rows : ℕ
  /-- Register holding the base address of the row-major numerator table. -/
  coeff : ℕ

/-- The memory `M` holds the pivot plan `P` in the cells `L`. -/
@[expose]
def PlanCells.Holds {t : ℕ} (L : PlanCells) (P : Plan t) (M : ℕ → ℤ) : Prop :=
  M L.rank = P.r ∧ M L.den = P.den ∧ 0 ≤ M L.rows ∧ 0 ≤ M L.coeff ∧
    (∀ a : Fin P.r, M ((M L.rows).toNat + a) = P.row a) ∧
    ∀ (i : Fin t) (a : Fin P.r), M ((M L.coeff).toNat + P.r * i + a) = P.coeff i a

namespace Machine

/-- There are `k` defined machine steps from `c` to `c'`. -/
@[expose]
def ListingSteps (I : ℕ → ℤ) (c : Config) (k : ℕ) (c' : Config) : Prop :=
  (next listingProgram I)^[k] c = c' ∧
    ∀ j < k, step listingProgram I ((next listingProgram I)^[j] c) ≠ none

/-- The run still belongs to this call, before its return instruction. -/
@[expose]
def BeforeSearchReturn (body depth : ℕ) (c : Config) : Prop :=
  (depth : ℤ) ≤ c.mem Code.Reg.depth ∧
    (c.pc = Code.Search.returnToParent body → (depth : ℤ) < c.mem Code.Reg.depth)

/-- The row on the stack at a child entry, read from the first coordinate to the last. -/
@[expose]
def scanChildRow (n base : ℕ) (c : Config) (j : Fin n) : ℤ :=
  c.mem (base + 2 * (n - 1 - j.val) + 1)

/-- A row scan runs local instructions and records the row at each direct child entry.
The child segment ends at its first return at the child's depth. Its push and pop
do not return from the enclosing scan. -/
inductive ListingScanTrace (I : ℕ → ℤ) (body n base depth : ℕ)
    (entered : (Fin n → ℤ) → Config → Prop) :
    Config → Nat → List (Fin n → ℤ) → Config → Prop
  | localRun {c c' : Config} {k : ℕ} :
      ListingSteps I c k c' →
      (∀ j < k, let q := (next listingProgram I)^[j] c
        q.pc ≠ Code.Search.enterChild body ∧ q.pc ≠ Code.Search.returnToParent body) →
      (∀ j ≤ k, ((next listingProgram I)^[j] c).mem Code.Reg.depth = c.mem Code.Reg.depth) →
      ListingScanTrace I body n base depth entered c k [] c'
  | child {c a z c' : Config} {k m : ℕ} :
      c.pc = Code.Search.enterChild body → c.mem Code.Reg.depth = depth →
      ListingSteps I c 4 a →
      (∀ j < 4, let q := (next listingProgram I)^[j] c
        BeforeSearchReturn body depth q ∧ (q.pc = Code.Search.enterChild body → j = 0)) →
      a.pc = Code.Search.testNode body →
      a.mem Code.Reg.depth = depth + 1 → entered (scanChildRow n base a) a →
      ListingSteps I a k z →
      (∀ j < k, BeforeSearchReturn body (depth + 1) ((next listingProgram I)^[j] a)) →
      z.pc = Code.Search.returnToParent body →
      z.mem Code.Reg.depth = depth + 1 →
      ListingSteps I z m c' →
      (∀ j < m, let q := (next listingProgram I)^[j] z
        BeforeSearchReturn body depth q ∧ q.pc ≠ Code.Search.enterChild body) →
      m ≤ 6 → c'.mem Code.Reg.depth = depth →
      c'.pc = (if n = 0 then Code.Search.returnToParent body else Code.Search.nextTrial body) →
      ListingScanTrace I body n base depth entered c (4 + k + m) [scanChildRow n base a] c'
  | append {c a c' : Config} {k l : ℕ} {u v : List (Fin n → ℤ)} :
      ListingScanTrace I body n base depth entered c k u a →
      ListingScanTrace I body n base depth entered a l v c' →
      ListingScanTrace I body n base depth entered c (k + l) (u ++ v) c'

/-- The scan lists each bounded row of target squared norm once in decreasing lexicographic
order from the last coordinate. It restores the caller's state and prefix at its return. -/
@[expose]
def ListingRowScanAt (I : ℕ → ℤ) (body n base j E : ℕ) (q : ℤ)
    (c : Config) (entered : (Fin n → ℤ) → Config → Prop) (restored : Config → Prop) : Prop :=
  ∃ k rows c', ListingScanTrace I body n base j entered c k rows c' ∧
    ListingSteps I c k c' ∧
    (∀ i < k, BeforeSearchReturn body j ((next listingProgram I)^[i] c)) ∧
    (∀ x : Fin n → ℤ, x ∈ rows ↔
      (∀ i, -(E : ℤ) ≤ x i ∧ x i ≤ E) ∧ ∑ i, x i ^ 2 = q) ∧
    rows.Nodup ∧ rows.Pairwise (fun x y => (List.ofFn y).reverse < (List.ofFn x).reverse) ∧
    c'.pc = Code.Search.returnToParent body ∧ restored c'

/-- The machine scans the next row at a passing prefix of an active search.
The entry, child and return states describe the layout of the search stack. -/
@[expose]
def ListingRowScan (I : ℕ → ℤ) (body stack n E : ℕ) (D : Alphabet)
    {h : ℕ} (G : ZMat h h) (state : List ℕ → Config → Prop)
    (entered : List ℕ → (Fin n → ℤ) → Config → Prop)
    (keeps : List ℕ → Config → Config → Prop) : Prop :=
  ∀ p c, c.pc = Code.Search.startScan body → state p c →
    Instructions.prefixTestPasses E n D G p = true → ∀ hj : p.length < h,
      ListingRowScanAt I body n (stack + 2 * (p.length * n)) p.length
        E (G ⟨p.length, hj⟩ ⟨p.length, hj⟩) c (entered p) (fun c' => state p c' ∧ keeps p c c')

/-- At the first inexact entry in row order, the earlier candidate entries hold their
quotients. The run loads this entry's numerator and the plan denominator for division.
The next three instructions branch to the return to search, before storing or advancing. -/
@[expose]
def ListingFirstInexactAt {t n : ℕ} (I : ℕ → ℤ) (P : Plan t) (Q : ZMat P.r n)
    (c : Config) : Prop :=
  let A := P.candidate Q
  ∀ (i : Fin t) (j : Fin n),
    (∀ (a : Fin t) (b : Fin n), a.val * n + b.val < i.val * n + j.val →
      P.den * A a b = P.numerator Q a b) →
    P.den * A i j ≠ P.numerator Q i j →
    ∃ d v e k l, ListingSteps I c k d ∧ d.pc = Code.Leaf.reconstructEntry Code.leafAt ∧
      d.mem Code.Reg.leafRow = i.val ∧ d.mem Code.Reg.leafColumn = j.val ∧
      (∀ (a : Fin t) (b : Fin n), a.val * n + b.val < i.val * n + j.val →
        d.mem (Code.candidateStart t n + a.val * n + b.val) = A a b) ∧
      ListingSteps I d l v ∧ v.pc = Code.Leaf.divideNumerator Code.leafAt ∧
      v.mem Code.Reg.leafRow = i.val ∧ v.mem Code.Reg.leafColumn = j.val ∧
      v.mem Code.Reg.leafSum = P.numerator Q i j ∧ v.mem Code.Reg.denominator = P.den ∧
      ListingSteps I v 3 e ∧ e.pc = Code.Leaf.returnToSearch Code.leafAt ∧
      e.records = c.records ∧ e.current = c.current

/-- A pivot leaf returns to the search. It writes the candidate exactly when the divisions
are exact, the pivot rows agree, and the candidate satisfies the Gram and entry conditions. -/
@[expose]
def ListingPivotLeafAt {t n : ℕ} (P : Plan t) (D : Alphabet) (B : Option ℕ)
    (G : ZMat t t) (Q : ZMat P.r n) (c : Config) : Prop :=
  let E := clippedBound D B G
  let A := P.candidate Q
  ListingFirstInexactAt (inputArray n D B G) P Q c ∧
  ∃ k c', ListingSteps (inputArray n D B G) c k c' ∧
    c'.pc = Code.Search.returnToParent (Code.pivotSearchAt + Code.Search.pivotStart.length) ∧
    c'.current = c.current ∧
    (P.verify D (some E) G Q A → c'.records = c.records ++ [rowMajor A]) ∧
    (¬ P.verify D (some E) G Q A → c'.records = c.records)

/-- An inexact quotient in the reconstruction branches directly to the return to search.
The branch runs before the candidate store or the advance to the next entry. -/
@[expose]
def ListingRejectsInexact : Prop :=
  ∀ (I : ℕ → ℤ) (c : Config),
    c.pc = Code.Leaf.divideNumerator Code.leafAt →
    let δ := c.mem Code.Reg.denominator
    let u := c.mem Code.Reg.leafSum
    δ ≠ 0 → δ * (u / δ) ≠ u →
    ∃ c', ListingSteps I c 3 c' ∧ c'.pc = Code.Leaf.returnToSearch Code.leafAt ∧
      c'.records = c.records ∧ c'.current = c.current

/-- On an integral positive semidefinite input of rank at most `n`, the machine accepts
the Bareiss pivot plan. It enters the pivot search with the plan and its principal Gram
matrix in memory. The search halts and writes each realization allowed by the input
alphabet and entry bound exactly once. -/
@[expose]
def ListingPivotPlan (L : PlanCells) : Prop :=
  ListingRejectsInexact ∧
  ∀ (t n : ℕ) (G : ZMat t t), ((Int.castRingHom ℝ).mapMatrix G).PosSemidef →
    ((Int.castRingHom ℝ).mapMatrix G).rank ≤ n →
    ∃ P : Plan t, P.Certified n G ∧ P.r = ((Int.castRingHom ℝ).mapMatrix G).rank ∧
      P.den = (G.submatrix P.row P.row).det ∧
      (∀ i a, P.coeff i a = Bareiss.cramerCoeff G P.row i a) ∧
      (∀ A : ZMat t n, rowGram A = G → P.den • A = P.coeff * A.submatrix P.row id) ∧
      ∀ (D : Alphabet) (B : Option ℕ),
        let I := inputArray n D B G
        ∃ k₁ k₂ k₃ c₁ c₂ c₃,
          ListingSteps I Config.init k₁ c₁ ∧
          c₁.pc = Code.pivotCopyAt ∧ L.Holds P c₁.mem ∧
          ListingSteps I c₁ k₂ c₂ ∧
          c₂.pc = L.search ∧ L.Holds P c₂.mem ∧ c₂.mem Code.Reg.searchRows = P.r ∧
          (∀ a b : Fin P.r,
            c₂.mem (Code.pivotGramBase + P.r * a.val + b.val) = G (P.row a) (P.row b)) ∧
          ListingSteps I c₂ k₃ c₃ ∧ HaltsAt listingProgram I (k₁ + k₂ + k₃) ∧
          c₃.records.Nodup ∧
          (∀ r, r ∈ c₃.records ↔ ∃ A ∈ boundedRealizations (n := n) D B G, r = rowMajor A) ∧
          let H := G.submatrix P.row P.row
          let E := clippedBound D (some (clippedBound D B G)) H
          ∀ p ∈ prefixes E n D H P.r,
            let Q := compositionMatrix E P.r n p
            ∃ m c, m ≤ k₃ ∧ ListingSteps I c₂ m c ∧
              c.pc = Code.Search.visitLeaf (Code.pivotSearchAt + Code.Search.pivotStart.length) ∧
              c.mem Code.Reg.depth = P.r ∧
              (∀ (a : Fin P.r) (j : Fin n),
                c.mem (Code.pivotStackStart n + 2 * (a.val * n + (n - 1 - j.val)) + 1) = Q a j) ∧
              ListingPivotLeafAt P D B G Q c

end Machine

end HadamardCount.Listing
