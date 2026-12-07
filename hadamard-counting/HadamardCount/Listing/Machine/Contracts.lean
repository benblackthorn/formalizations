/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Statements.ListingMethod
public import HadamardCount.Listing.Machine.Layout
public import HadamardCount.Listing.Machine.EliminationOption

/-!
# Phase contracts for the listing machine

Each phase identifies its exit configuration and bounds the sum of its instruction costs
and the space at each configuration. The row scan uses the contract of the child subtree.
-/

public section

namespace HadamardCount.Listing.Machine

open Code
open Instructions

/-- The input and the meter charges shared by the two search routes. -/
structure Instance where
  /-- Number of rows of the target matrix (and dimension of the Gram matrix). -/
  t : ℕ
  /-- Number of columns of the target matrix. -/
  n : ℕ
  /-- Target `t × t` integer Gram matrix. -/
  G : ZMat t t
  /-- Allowed entry alphabet for the target matrix. -/
  D : Alphabet
  /-- Optional upper bound on the absolute value of matrix entries. -/
  B : Option ℕ

namespace Instance

/-- Encoded machine input array for the instance. -/
abbrev input (x : Instance) := inputArray x.n x.D x.B x.G
/-- Bit-size measure of the encoded input for the instance. -/
abbrev size (x : Instance) := inputSize x.t
/-- Functional first-setup result for the instance. -/
abbrev setup (x : Instance) := Setup.prepare x.n x.D x.B x.G
/-- Clipped nonnegative entry magnitude bound after first setup. -/
abbrev E (x : Instance) := clippedBound x.D x.B x.G
/-- Bit width of the input Gram matrix entries. -/
abbrev b (x : Instance) := gramBits x.G
/-- Coefficient bit width used by Bareiss elimination. -/
abbrev bc (x : Instance) := Elimination.coeffBits x.t x.n x.b
/-- Metered functional Bareiss elimination result for the instance. -/
abbrev elimination (x : Instance) := Elimination.certifiedPlan x.n x.G
/-- Word bit width for the instance parameters. -/
abbrev W (x : Instance) := wordBits x.t x.n x.b

end Instance

/-- A segment of the fixed program, with bounds on total cost and peak space. -/
@[expose] def Segment (x : Instance) (c : Config) (T S : ℕ) (post : Config → Prop) : Prop :=
  ∃ k c', Within listingProgram x.input x.size c k T S c' ∧ post c'

/-- Every configuration retains the contents and written status outside the phase's cells.
Every changed cell fits the phase width. -/
@[expose] def SegmentWithWrites (x : Instance) (c : Config) (T S W : ℕ) (cells : Finset ℕ)
    (post : Config → Prop) : Prop :=
  ∃ k c', Within listingProgram x.input x.size c k T S c' ∧
    (∀ j ≤ k, Agrees cells (2 ^ W - 1) c ((next listingProgram x.input)^[j] c)) ∧ post c'

/-- The maximum entry, largest diagonal entry, diagonal flag and clipped bound. -/
@[expose] def FirstSetupState (x : Instance) (c : Config) : Prop :=
  c.mem Reg.maximumEntry = x.setup.maxEntry ∧ c.mem Reg.maxDiagonal = maxDiag x.G ∧
    c.mem Reg.nonnegative = (if nonnegative x.G then 1 else 0) ∧
    c.mem Reg.entryLimit = x.E

/-- Run the first setup. It reserves the cost of halt when the diagonal is negative. -/
@[expose] def FirstSetupContract : Prop :=
  ∀ x : Instance, ∃ T,
    T + 3 * boundTerm x.B + (if nonnegative x.G then 0 else 1) ≤ x.setup.spent ∧
    Segment x Config.init T x.setup.space fun c =>
      c.pc = (if nonnegative x.G then eliminationAt else FirstSetup.halt firstSetupAt) ∧
        FirstSetupState x c ∧ c.current = [] ∧ c.records = []

/-- The cells holding the plan at the entry to the pivot search. -/
@[expose] def planCells : PlanCells :=
  ⟨pivotSearchAt, Reg.rank, Reg.denominator, Reg.pivotRowsBase, Reg.coefficientsBase⟩

/-- The bases and coefficient bounds established before trying any pivot. -/
@[expose] def EliminationState (x : Instance) (c : Config) : Prop :=
  FirstSetupState x c ∧
  c.mem Reg.gramBitCount = x.b ∧ c.mem Reg.coefficientBits = x.bc ∧
  c.mem Reg.positiveCap = (2 : ℤ) ^ x.bc ∧ c.mem Reg.negativeCap = -(2 : ℤ) ^ x.bc ∧
  c.mem Reg.gramCells = x.t * x.t ∧ c.mem Reg.pivotRowsBase = eliminationStart x.n ∧
  c.mem Reg.firstTableBase = eliminationStart x.n + x.t ∧
  c.mem Reg.secondTableBase = eliminationStart x.n + x.t + 2 * x.t * x.t ∧
  c.mem Reg.termsBase = eliminationStart x.n + x.t + 4 * x.t * x.t ∧
  c.mem Reg.coefficientsBase = eliminationStart x.n + 2 * x.t + 4 * x.t * x.t ∧
  c.mem Reg.candidateBase = candidateStart x.t x.n ∧
  c.mem Reg.fullStackBase = fullStackStart x.t x.n

/-- The original setup and the written elimination cells fit their respective charges. -/
@[expose] def EliminationSpace (x : Instance) (c : Config) : Prop :=
  space x.input x.size {c with written := c.written \ Phase.elimination.cells x.t x.n} ≤
    x.setup.space ∧
  ∀ a ∈ c.written ∩ Phase.elimination.cells x.t x.n,
    cellBits (c.mem a) ≤ Elimination.wordBits x.t x.n x.b + 1

/-- Bit-time allowance for each of the six elimination sub-phases. -/
abbrev eliminationCost (x : Instance) := x.elimination.bitTime / 6
/-- Peak space allowance during the elimination phase. -/
abbrev eliminationSpaceLimit (x : Instance) := x.setup.space + x.elimination.storage

/-- The Option computations at the boundaries of the elimination block. -/
structure OptionElimination (x : Instance) where
  /-- Optional list of selected pivot row indices. -/
  select : Option (Array (Fin x.t))
  /-- Construction of the augmented elimination grid from selected pivot rows. -/
  grid : Array (Fin x.t) → Option (Elimination.Grid x.t x.bc)
  /-- Fraction-free Gauss-Jordan elimination returning the reduced grid and denominator. -/
  gaussJordan : ℕ → Elimination.Grid x.t x.bc →
    Option (Elimination.Grid x.t x.bc × Elimination.Word x.bc)
  /-- Extraction of the transposed Cramer numerators into a Bareiss run. -/
  numerators : Array (Fin x.t) → Elimination.Grid x.t x.bc → Elimination.Word x.bc →
    Option (Elimination.BareissRun x.t x.bc)
  /-- Verification of the Bareiss run, returning the checked pivot plan on success. -/
  certificate : Elimination.BareissRun x.t x.bc → Option (Plan x.t)

/-- The fuel-free elimination at the input's coefficient width. -/
@[expose] def optionElimination (x : Instance) : OptionElimination x where
  select := EliminationOption.select x.n x.bc x.G
  grid := EliminationOption.proposalGrid x.n x.bc x.G
  gaussJordan := EliminationOption.gaussJordan
  numerators := EliminationOption.numerators
  certificate := EliminationOption.certificate x.n x.G

/-- Compose the five computations in the order of elimination. -/
@[expose] def OptionElimination.run {x : Instance} (e : OptionElimination x) : Option (Plan x.t) :=
  e.select.bind fun rows => (e.grid rows).bind fun A =>
    (e.gaussJordan rows.size A).bind fun (Y, d) =>
      (e.numerators rows Y d).bind e.certificate

/-- With ample fuel the metered elimination gives exactly the same optional plan. -/
@[expose] def FuelErasureContract (x : Instance) (e : OptionElimination x) : Prop :=
  ∀ fuel, Elimination.quota x.t x.n x.b ≤ fuel →
    e.run = ((Elimination.proposeAndCertify x.bc x.n x.G).run fuel).1.map (fun z => z.val.plan)

/-- The selected pivot row indices in order. -/
@[expose] def HoldsRows (x : Instance) (rows : Array (Fin x.t)) (c : Config) : Prop :=
  c.mem Reg.rank = rows.size ∧ rows.size ≤ x.t ∧ rows.size ≤ x.n ∧
    ∀ a : Fin rows.size, c.mem (eliminationStart x.n + a.val) = rows[a.val].val

/-- The read and write pointers take the two table bases in either order. -/
@[expose] def TableBases (c : Config) : Prop :=
  ((c.mem Reg.readTable = c.mem Reg.firstTableBase ∧
    c.mem Reg.writeTable = c.mem Reg.secondTableBase) ∨
   (c.mem Reg.readTable = c.mem Reg.secondTableBase ∧
    c.mem Reg.writeTable = c.mem Reg.firstTableBase))

/-- The contents of the current table in row order. -/
@[expose] def HoldsGrid (x : Instance) (A : Elimination.Grid x.t x.bc) (c : Config) : Prop :=
  TableBases c ∧ ∀ k : Fin (A.rows * A.cols),
    c.mem ((c.mem Reg.readTable).toNat + k.val) = (A.words.get k).val

/-- An elimination phase with a success exit and the common rejection exit. -/
@[expose] def EliminationSegment (x : Instance) {α : Type} (c : Config) (out : Option α)
    (success : ℕ) (post : α → Config → Prop) : Prop :=
  Segment x c (eliminationCost x) (eliminationSpaceLimit x) fun c' =>
    EliminationState x c' ∧ EliminationSpace x c' ∧
      c'.current = c.current ∧ c'.records = c.records ∧
      match out with
      | none => c'.pc = fullSetupAt
      | some a => c'.pc = success ∧ post a c'

/-- Compute the widths, coefficient caps and bases of the elimination arrays. -/
@[expose] def EliminationSetupContract (x : Instance) : Prop :=
  ∀ c, c.pc = eliminationAt → FirstSetupState x c →
    space x.input x.size c ≤ x.setup.space →
    EliminationSegment x c (some ()) (Elimination.selectPivots eliminationAt) (fun _ _ => True)

/-- Select pivots by Schur updates. -/
@[expose] def SelectionContract (x : Instance) (e : OptionElimination x) : Prop :=
  ∀ c, c.pc = Elimination.selectPivots eliminationAt → EliminationState x c →
    EliminationSpace x c →
    EliminationSegment x c e.select (Elimination.checkRank eliminationAt)
      (fun rows c' => HoldsRows x rows c' ∧ TableBases c')

/-- Build the augmented grid for the selected rows. -/
@[expose] def ProposalGridContract (x : Instance) (e : OptionElimination x) : Prop :=
  ∀ c rows, c.pc = Elimination.checkRank eliminationAt → EliminationState x c →
    EliminationSpace x c → HoldsRows x rows c → TableBases c →
    EliminationSegment x c (e.grid rows) (Elimination.startGaussJordan eliminationAt)
      (fun A c' => HoldsRows x rows c' ∧ HoldsGrid x A c' ∧
        A.rows = rows.size ∧ A.cols = rows.size + x.t ∧
        c'.mem Reg.augmentedColumns = A.cols ∧ c'.mem Reg.tableCells = A.rows * A.cols)

/-- Run fraction-free Gauss-Jordan on the augmented grid. -/
@[expose] def GaussJordanContract (x : Instance) (e : OptionElimination x) : Prop :=
  ∀ c rows A, c.pc = Elimination.startGaussJordan eliminationAt → EliminationState x c →
    EliminationSpace x c → HoldsRows x rows c → HoldsGrid x A c →
    A.rows = rows.size → A.cols = rows.size + x.t →
    c.mem Reg.augmentedColumns = A.cols → c.mem Reg.tableCells = A.rows * A.cols →
    EliminationSegment x c (e.gaussJordan rows.size A) (Elimination.startCoefficients eliminationAt)
      (fun (Y, d) c' => HoldsRows x rows c' ∧ HoldsGrid x Y c' ∧
        Y.rows = rows.size ∧ Y.cols = rows.size + x.t ∧
        c'.mem Reg.augmentedColumns = Y.cols ∧ c'.mem Reg.previousPivot = d.val)

/-- Store the denominator and the transposed coefficient block. -/
@[expose] def NumeratorsContract (x : Instance) (e : OptionElimination x) : Prop :=
  ∀ c rows Y d, c.pc = Elimination.startCoefficients eliminationAt → EliminationState x c →
    EliminationSpace x c → HoldsRows x rows c → HoldsGrid x Y c →
    Y.rows = rows.size → Y.cols = rows.size + x.t →
    c.mem Reg.augmentedColumns = Y.cols → c.mem Reg.previousPivot = d.val →
    EliminationSegment x c (e.numerators rows Y d) (Elimination.checkDenominator eliminationAt)
      (fun z c' => HoldsRows x z.rows c' ∧ planCells.Holds z.plan c'.mem)

/-- Check all certificate equations in the order of the machine's loops. -/
@[expose] def CertificateContract (x : Instance) (e : OptionElimination x) : Prop :=
  ∀ c z, c.pc = Elimination.checkDenominator eliminationAt → EliminationState x c →
    EliminationSpace x c → HoldsRows x z.rows c → planCells.Holds z.plan c.mem →
    EliminationSegment x c (e.certificate z) pivotCopyAt (fun P c' => planCells.Holds P c'.mem)

/-- The Option computations and the six consecutive runs of elimination. -/
@[expose] def EliminationContracts : Prop :=
  ∀ x : Instance, let e := optionElimination x
    FuelErasureContract x e ∧ EliminationSetupContract x ∧ SelectionContract x e ∧
    ProposalGridContract x e ∧ GaussJordanContract x e ∧ NumeratorsContract x e ∧
    CertificateContract x e

/-- The principal submatrix in the pivot Gram array. -/
@[expose] def HoldsPivotGram {x : Instance} (P : Plan x.t) (c : Config) : Prop :=
  ∀ i j : Fin P.r, c.mem (pivotGramBase + P.r * i.val + j.val) = x.G (P.row i) (P.row j)

/-- Copy the pivot Gram matrix and retain the plan and first setup. -/
@[expose] def PivotCopyContract : Prop :=
  ∀ (x : Instance) (P : Plan x.t) c, c.pc = pivotCopyAt → P.Certified x.n x.G →
    EliminationState x c → planCells.Holds P c.mem →
    space x.input x.size c ≤ eliminationSpaceLimit x →
    Segment x c (pivotCopyTime P.r x.W) (eliminationSpaceLimit x + pivotCopySpace P.r x.W)
      fun c' => c'.pc = pivotSetupAt ∧ EliminationState x c' ∧
        planCells.Holds P c'.mem ∧ HoldsPivotGram P c' ∧
        c'.current = c.current ∧ c'.records = c.records

/-- The full search or the search on the pivot rows of the supplied plan. -/
inductive Route (x : Instance) where
  | full
  | pivot (P : Plan x.t)

namespace Route

variable {x : Instance}

/-- Number of rows searched on this route (`x.t` for full, `P.r` for pivot). -/
@[expose] def rows : Route x → ℕ
  | .full => x.t
  | .pivot P => P.r

/-- Active square Gram matrix for this route (input `G` or its pivot submatrix). -/
@[expose] def gram : (r : Route x) → ZMat r.rows r.rows
  | .full => x.G
  | .pivot P => x.G.submatrix P.row P.row

/-- Program start address of the second-setup block for this route. -/
@[expose] def setupAt : Route x → ℕ
  | .full => fullSetupAt
  | .pivot _ => pivotSetupAt

/-- Program start address of the search block for this route. -/
@[expose] def searchAt : Route x → ℕ
  | .full => fullSearchAt
  | .pivot _ => pivotSearchAt

/-- Program start address of `searchBody` for this route. -/
@[expose] def bodyAt : Route x → ℕ
  | .full => fullSearchAt + Code.Search.fullStart.length
  | .pivot _ => pivotSearchAt + Code.Search.pivotStart.length

/-- Base memory address of the search stack for this route. -/
@[expose] def stack : Route x → ℕ
  | .full => fullStackStart x.t x.n + 2
  | .pivot _ => pivotStackStart x.n

/-- Memory cells writable by the search phase on this route. -/
@[expose] def cells (r : Route x) : Finset ℕ :=
  Finset.Ico 31 56 ∪ Finset.Ico r.stack (r.stack + 2 * (r.rows * x.n)) ∪
    match r with
    | .full => ∅
    | .pivot _ => Finset.Ico (pivotMatrixStart x.n) (pivotMatrixStart x.n + r.rows * x.n)

/-- Peak space bound entering the second-setup block on this route. -/
@[expose] def beforeSetupSpace : Route x → ℕ
  | .full => eliminationSpaceLimit x
  | .pivot P => eliminationSpaceLimit x + pivotCopySpace P.r x.W

/-- Functional second-setup result for the route's active Gram matrix. -/
abbrev setup (r : Route x) := Setup.prepare x.n x.D (some x.E) r.gram
/-- Clipped entry magnitude bound for the route's active search. -/
abbrev E (r : Route x) := clippedBound x.D (some x.E) r.gram
/-- Search word bit width for the route's active Gram matrix. -/
abbrev W (r : Route x) := wordBits r.rows x.n (gramBits r.gram)

/-- The largest magnitude that fits the route width. -/
abbrev valueCap (r : Route x) : ℕ := 2 ^ r.W - 1
/-- Peak space bound entering the search block after second setup on this route. -/
abbrev baseSpace (r : Route x) := r.beforeSetupSpace + r.setup.space

/-- The original input data, pointers and (on the pivot route) the plan and copied Gram. -/
@[expose] def ready (r : Route x) (c : Config) : Prop :=
  nonnegative x.G = true ∧ EliminationState x c ∧
    match r with
    | .full => True
    | .pivot P => (x.elimination.plan = some P) ∧ planCells.Holds P c.mem ∧ HoldsPivotGram P c

/-- The row count, diagonal stride and clipped bound of the active Gram matrix. -/
@[expose] def readyToSearch (r : Route x) (c : Config) : Prop :=
  r.ready c ∧ c.mem Reg.searchRows = r.rows ∧
    c.mem Reg.searchStride = r.rows + 1 ∧ c.mem Reg.searchMaxDiagonal = maxDiag r.gram ∧
    c.mem Reg.searchBound = r.E ∧ c.mem Reg.negSearchBound = -(r.E : ℤ)

/-- The meter of a subtree, started with an empty list of matrices. The full route has no
additional leaf charge. -/
@[expose] def meter (r : Route x) (d : ℕ) (p : List ℕ) :
    MeteredSearch (Output.Charges (List (ZMat x.t x.n))) :=
  match r with
  | .full =>
    let E := (Route.full (x := x)).E
    let z := Listing.Search.run E x.n x.D x.G
      (fun q s => compositionMatrix E x.t x.n q :: s) d p []
    ⟨⟨z.outputState, 0, 0⟩, z.spent, z.high⟩
  | .pivot P =>
    let r := Route.pivot P
    Listing.Search.run r.E x.n x.D r.gram
      (fun q => Output.meteredWrite P x.D x.E x.bc x.G List.cons
        (compositionMatrix r.E r.rows x.n q)) d p ⟨[], 0, 0⟩

end Route

/-- The second setup, with the active Gram matrix supplied by the route. -/
@[expose] def SecondSetupContract : Prop :=
  ∀ (x : Instance) (r : Route x) c, c.pc = r.setupAt → r.ready c →
    space x.input x.size c ≤ r.beforeSetupSpace →
    Segment x c r.setup.spent r.baseSpace fun c' =>
      c'.pc = r.searchAt ∧ r.readyToSearch c' ∧
        c'.current = c.current ∧ c'.records = c.records

/-- Each prefix row stores its decoded entries at odd offsets in its stack level,
in decreasing coordinate order. -/
@[expose] def SearchState {x : Instance} (r : Route x) (p : List ℕ) (c : Config) : Prop :=
  r.readyToSearch c ∧ c.current = [] ∧ p.length ≤ r.rows ∧
    (∀ w ∈ p, w < radix r.E ^ x.n) ∧
    c.mem Reg.rowCells = 2 * x.n ∧ c.mem Reg.stackBase = r.stack ∧
    c.mem Reg.depth = p.length ∧ c.mem Reg.rowBase = r.stack + 2 * (p.length * x.n) ∧
    c.mem Reg.rowEnd = (r.stack : ℤ) + 2 * ((p.length + 1) * x.n) - 2 ∧
    c.mem Reg.levelAddress = (r.stack : ℤ) + 2 * (p.length * x.n) - 2 ∧
    (match r with
      | .full => True
      | .pivot _ => c.mem Reg.pivotMatrixBase = pivotMatrixStart x.n) ∧
    ∀ (i : Fin r.rows) (j : Fin x.n), i.val < p.length →
      c.mem (r.stack + 2 * (i.val * x.n + (x.n - 1 - j.val)) + 1) =
        decode r.E r.rows x.n p i j

/-- Every residual and digit cell below the next row retains its value. -/
@[expose] def KeepsPrefix {x : Instance} (r : Route x) (p : List ℕ) (c c' : Config) : Prop :=
  ∀ a ∈ Finset.Ico r.stack (r.stack + 2 * (p.length * x.n)), c'.mem a = c.mem a

/-- The parent passes and the new row has the target squared norm. -/
@[expose] def NewRow {x : Instance} (r : Route x) (p : List ℕ) (w : ℕ) : Prop :=
  prefixTestPasses r.E x.n x.D r.gram p = true ∧ w < radix r.E ^ x.n ∧
    Listing.Search.rowNormSq r.E x.n w = Listing.Search.nextTarget r.gram p

namespace ScanTrace

/-- At a child entry the newest row has its code and the prefix occupies the stack. -/
@[expose] def ChildEntry {x : Instance} (r : Route x) (p : List ℕ) (row : Fin x.n → ℤ)
    (c : Config) : Prop :=
  ∃ w, row = decodeRow r.E x.n w ∧ SearchState r (w :: p) c ∧ NewRow r p w

end ScanTrace

/-- During the search, changed cells are search cells or cells of a pivot leaf. Each
region keeps its own width. No leaf cells change when the leaf meter stays at zero. -/
@[expose] def SearchWrites {x : Instance} (r : Route x) (p : List ℕ) (leafSpace : ℕ)
    (c c' : Config) : Prop :=
  ∀ a, (c'.mem a = c.mem a ∧ (a ∈ c'.written ↔ a ∈ c.written)) ∨
    a ∈ c'.written ∧
      ((a ∈ r.cells ∧ a ∉ Finset.Ico r.stack (r.stack + 2 * (p.length * x.n)) ∧
          cellBits (c'.mem a) ≤ r.W + 1) ∨
       (0 < leafSpace ∧ a ∈ Phase.leaf.cells x.t x.n ∧
          cellBits (c'.mem a) ≤ Leaf.leafWordBits x.t x.n x.b x.bc + 1))

/-- A search run with its write bounds at every intermediate configuration. -/
@[expose] def SearchSegment {x : Instance} (r : Route x) (p : List ℕ) (leafSpace : ℕ)
    (c : Config) (T S : ℕ) (post : Config → Prop)
    (during : Config → Prop := fun _ => True) : Prop :=
  ∃ k c', Within listingProgram x.input x.size c k T S c' ∧
    (∀ j ≤ k, SearchWrites r p leafSpace c ((next listingProgram x.input)^[j] c)) ∧
    post c' ∧ ∀ j < k, during ((next listingProgram x.input)^[j] c)

/-- Test the newest row and all its pairs with earlier rows. The rest of the prefix has
already passed. The test returns to the caller, starts a scan or enters the leaf. -/
@[expose] def NodeTestContract : Prop :=
  ∀ (x : Instance) (r : Route x) p w c,
    c.pc = Code.Search.testNode r.bodyAt → SearchState r (w :: p) c → NewRow r p w →
    let C := charge r.rows x.n x.D (w :: p) - outputWork (p.length + 1) r.rows x.n
    SegmentWithWrites x c ((r.W + 1)^2 * C)
      (space x.input x.size c + 25 * (r.W + 1)) r.W (Finset.Ico 37 48) fun c' =>
        SearchState r (w :: p) c' ∧ KeepsPrefix r (w :: p) c c' ∧ c'.records = c.records ∧
        c'.pc = if prefixTestPasses r.E x.n x.D r.gram (w :: p) then
          if p.length + 1 = r.rows then Code.Search.visitLeaf r.bodyAt
          else Code.Search.startScan r.bodyAt
        else Code.Search.returnToParent r.bodyAt

/-- The leaf array stores the supplied matrix in row-major order. -/
@[expose] def HoldsCandidate {x : Instance} (A : ZMat x.t x.n) (c : Config) : Prop :=
  ∀ (i : Fin x.t) (j : Fin x.n),
    c.mem (candidateStart x.t x.n + i.val * x.n + j.val) = A i j

/-- The reconstruction and tests of a pivot leaf, starting with the pivot rows on the
stack. The successful exit begins output; the other exit resumes the search. -/
@[expose] def LeafCheckContract : Prop :=
  ∀ (x : Instance) (P : Plan x.t) p c,
    let r := Route.pivot P
    let Q := compositionMatrix r.E P.r x.n p
    let W := Leaf.leafWordBits x.t x.n x.b x.bc
    c.pc = Code.Search.visitLeaf r.bodyAt → SearchState r p c → p.length = P.r →
    prefixTestPasses r.E x.n x.D r.gram p = true →
    let leafSpace := Leaf.leafSpace P x.D x.E x.b x.bc Q
    SearchSegment r p leafSpace c
      ((W + 1)^2 * Leaf.accessOps x.t x.n * (Leaf.test P x.D x.E Q).ops 0)
      (space x.input x.size c + leafSpace + (r.W + 1) * (25 + P.r * x.n)) (fun c' =>
        SearchState r p c' ∧ KeepsPrefix r p c c' ∧ c'.records = c.records ∧
        match Leaf.checked P x.D x.E x.G Q with
        | none => c'.pc = Code.Search.returnToParent r.bodyAt
        | some A => c'.pc = Code.Leaf.startOutput leafAt ∧ HoldsCandidate A c' ∧
          c'.mem Reg.leafCells = x.t * x.n) (fun c' => c'.mem Reg.depth = p.length)

/-- Write one full-search leaf, or write the checked candidate on the pivot route. -/
@[expose] def OutputContract : Prop :=
  (∀ (x : Instance) p c,
    let r := Route.full (x := x)
    c.pc = Code.Search.visitLeaf r.bodyAt → SearchState r p c → p.length = x.t →
    SegmentWithWrites x c ((r.W + 1)^2 * outputWork p.length x.t x.n)
      (space x.input x.size c + 25 * (r.W + 1)) r.W (Finset.Ico 39 41 ∪ Finset.Ico 51 54) fun c' =>
        c'.pc = Code.Search.returnToParent r.bodyAt ∧ SearchState r p c' ∧
        KeepsPrefix r p c c' ∧
        c'.records = c.records ++ [rowMajor (compositionMatrix r.E x.t x.n p)]) ∧
  (∀ (x : Instance) (P : Plan x.t) p c (A : ZMat x.t x.n),
    let r := Route.pivot P
    let W := Leaf.leafWordBits x.t x.n x.b x.bc
    c.pc = Code.Leaf.startOutput leafAt → SearchState r p c → HoldsCandidate A c →
    c.mem Reg.leafCells = x.t * x.n → (∀ i j, (A i j).natAbs ≤ x.E) →
    SegmentWithWrites x c ((W + 1)^2 * Leaf.accessOps x.t x.n * Leaf.outputOps x.t x.n P.r)
      (space x.input x.size c + (Phase.leaf.cells x.t x.n).card * (W + 1))
      W (Phase.leaf.cells x.t x.n) fun c' =>
        c'.pc = Code.Search.returnToParent r.bodyAt ∧ SearchState r p c' ∧
        KeepsPrefix r p c c' ∧ c'.records = c.records ++ [rowMajor A])

/-- One subtree at remaining depth d, entered at a child with an already passing parent.
The run stops before popping the row. -/
@[expose] def TreeAt (d : ℕ) : Prop :=
  ∀ (x : Instance) (r : Route x) p w c,
    c.pc = Code.Search.testNode r.bodyAt → SearchState r (w :: p) c →
    NewRow r p w → (w :: p).length + d = r.rows →
    let z := r.meter d (w :: p)
    SearchSegment r (w :: p) z.outputState.high c ((r.W + 1)^2 * z.spent + z.outputState.spent)
      (space x.input x.size c + (r.W + 1) * z.high + z.outputState.high) (fun c' =>
        c'.pc = Code.Search.returnToParent r.bodyAt ∧ SearchState r (w :: p) c' ∧
        KeepsPrefix r (w :: p) c c' ∧
        c'.records = c.records ++ (z.outputState.outputState.map rowMajor).reverse)
      (BeforeSearchReturn r.bodyAt (w :: p).length)

/-- Scan the next row in radix order. Each surviving code is run as a child at depth d,
and the caller's prefix and cursor are restored when the scan finishes. -/
@[expose] def ScanAt (d : ℕ) : Prop :=
  ∀ (x : Instance) (r : Route x) p c,
    c.pc = Code.Search.startScan r.bodyAt → SearchState r p c →
    prefixTestPasses r.E x.n x.D r.gram p = true → p.length + (d + 1) = r.rows →
    let z := r.meter (d + 1) p
    SearchSegment r p z.outputState.high c
      ((r.W + 1)^2 * (z.spent - charge r.rows x.n x.D p) + z.outputState.spent)
      (space x.input x.size c + (r.W + 1) * z.high + z.outputState.high) (fun c' =>
        c'.pc = Code.Search.returnToParent r.bodyAt ∧ SearchState r p c' ∧
        KeepsPrefix r p c c' ∧
        c'.records = c.records ++ (z.outputState.outputState.map rowMajor).reverse)
      (BeforeSearchReturn r.bodyAt p.length)

/-- The scan uses the run of each child and gives the run of the whole scan. -/
@[expose] def RowScanContract : Prop := ∀ d, TreeAt d → ScanAt d

/-- The local control and preserved cells of a child subtree at a leaf or one level above a subtree
with a checked contract. -/
@[expose] def SearchInductionContract : Prop :=
  NodeTestContract → LeafCheckContract → OutputContract →
    (TreeAt 0 ∧ ∀ d, TreeAt d → ScanAt d → TreeAt (d + 1))

/-- Start and finish the search at the empty prefix. The search charge includes halt. -/
@[expose] def SearchRootContract : Prop :=
  RowScanContract → LeafCheckContract → OutputContract → (∀ d, TreeAt d) →
  ∀ (x : Instance) (r : Route x) c, c.pc = r.searchAt → r.readyToSearch c →
    c.current = [] → c.records = [] → space x.input x.size c ≤ r.baseSpace →
    let z := r.meter r.rows []
    ∃ T, T + 1 ≤ (r.W + 1)^2 * z.spent + z.outputState.spent ∧
      Segment x c T (r.baseSpace + (r.W + 1) * (10 + z.high) + z.outputState.high) fun c' =>
        listingProgram[c'.pc]? = some .halt ∧ c'.current = [] ∧
        c'.records = (z.outputState.outputState.map rowMajor).reverse

/-- The search stack lies above the registers. -/
theorem stack_lo {x : Instance} (r : Route x) : 128 ≤ r.stack := by
  cases r <;>
    simp only [Route.stack, pivotStackStart, fullStackStart, candidateStart, eliminationStart] <;>
    omega

/-- Bound the number of cells of the active search. -/
theorem Route.cells_card_le {x : Instance} (r : Route x) :
    r.cells.card ≤ 25 + 3 * (r.rows * x.n) := by
  unfold Route.cells
  apply (Finset.card_union_le ..).trans
  refine (Nat.add_le_add_right (Finset.card_union_le ..) _).trans ?_
  cases r <;> simp [Nat.card_Ico] <;> omega

/-- The charge of a prefix includes its output and test operations. -/
theorem charge_lower {x : Instance} (r : Route x) (p : List ℕ) :
    19 + 4 * (r.rows * x.n) ≤ charge r.rows x.n x.D p := by
  have h := Nat.mul_le_mul_left (r.rows * x.n) (show 4 ≤ coordWork p.length x.n + 4 by omega)
  unfold charge outputWork
  rw [show 4 * (r.rows * x.n) = (r.rows * x.n) * 4 from Nat.mul_comm ..]
  rw [Nat.mul_add, ← Nat.mul_assoc r.rows x.n]
  omega

/-- A stack frame pays for the cells of the active search. -/
theorem stackWords_cells {x : Instance} (r : Route x) (p : List ℕ) :
    r.cells.card ≤ stackFrameWords r.rows x.n x.D p := by
  have hc := charge_lower r p
  have ha := r.cells_card_le
  unfold stackFrameWords
  omega

/-- Bound the number of cells of the leaf check. -/
theorem leaf_card (x : Instance) :
    (Phase.leaf.cells x.t x.n).card ≤ 24 + x.t * x.n := by
  unfold Phase.cells
  apply le_trans (Finset.card_union_le _ _)
  simp [Phase.registerBounds, Phase.arrays, fullStackStart]

/-- The first and second buffers of the augmented elimination table. -/
abbrev firstTableStart (x : Instance) : ℕ := eliminationStart x.n + x.t

/-- Base memory address of the second buffer of the augmented elimination table. -/
abbrev secondTableStart (x : Instance) : ℕ := firstTableStart x + 2 * x.t * x.t

/-- The array of Cramer numerators. -/
@[expose] def coefficientArrayStart (x : Instance) : ℕ :=
  eliminationStart x.n + 2 * x.t + 4 * x.t * x.t

/-- The largest magnitude accepted for an elimination coefficient. -/
abbrev coefficientCap (x : Instance) : ℕ := 2 ^ x.bc

/-- A bound on the integers in the exact quotient. -/
abbrev eliminationScratchBound (x : Instance) : ℕ := 2 ^ (2 * x.bc + 2)

/-- Every Gram entry fits within the elimination coefficient cap. -/
theorem gramEntry_le_coefficientCap (x : Instance) (i j : Fin x.t) :
    (x.G i j).natAbs ≤ coefficientCap x := by
  have hb : x.b ≤ x.bc := by
    change x.b ≤ 4 * (x.t + x.n + 2) * (x.b + x.t + 2) + 4
    nlinarith [show 2 ≤ x.t + x.n + 2 by omega]
  have h : 2 + maxEntry x.G ≤ 2 ^ x.b := Nat.le_pow_clog (by decide) _
  exact (Instructions.entry_le x.G i j).trans
    ((show maxEntry x.G ≤ 2 ^ x.b by omega).trans (Nat.pow_le_pow_right (by decide) hb))

/-- The scratch bound covers the coefficient cap. -/
theorem coefficientCap_le_eliminationScratchBound (x : Instance) :
    2 ^ x.bc ≤ eliminationScratchBound x :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- The scratch bound covers the difference of two coefficient products. -/
theorem twice_coefficientCap_sq_le_eliminationScratchBound (x : Instance) :
    2 * (2 ^ x.bc)^2 ≤ eliminationScratchBound x := by
  change 2 * (2 ^ x.bc)^2 ≤ 2 ^ (2 * x.bc + 2)
  rw [show 2 * x.bc + 2 = 2 + x.bc * 2 by omega, pow_add, pow_mul]
  omega

/-- The sum of the size parameters that bound elimination. -/
abbrev parameterSum (x : Instance) : ℕ := x.t + x.n + x.b + 2

/-- The elimination exit on rejection. -/
abbrev eliminationRejectAt : ℕ := Code.Elimination.rejected eliminationAt

end HadamardCount.Listing.Machine
