module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.CycleLists

/-!
# Prime partitions and signed rows at length nineteen

The order of the blocks in a list is immaterial. Keeping the phase of each block
lets us count cycles through one and compare splittings at opposite lags.
-/

public section

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag cycleBag)

namespace Order19

/-- Sites with multiplication denoting addition of times. -/
abbrev Time := CyclicTime 19

/-- Use the same witness for arithmetic on the time group in each statement. -/
scoped instance timeNeZero : NeZero 19 := inferInstance

/-- A row, before choosing an alphabet or a normalizing phase. -/
abbrev Row := Time → ℂ

/-- Cycle lists indexed by all lags. `InverseLags` requires an empty list at the identity. -/
abbrev Lags := Time → List CycleData

/-- Opposite lags have inverse cycles, allowing permutations and distinct choices
of the representative phase of the same cycle. -/
@[expose]
noncomputable def InverseLags (k : ℕ) (A B : Row) (R : Lags) : Prop :=
  R 1 = [] ∧ (∀ t : Time, t ≠ 1 → Decomposes k (rowBag (correctedList A B t)) (R t)) ∧
    ∀ t : Time, ((R t⁻¹).map fun c => (c.1, cycleBag c.1 c.2)).Perm
      ((R t).map fun c => (c.1, (cycleBag c.1 c.2).map star))

/-- The fourteen partitions in (24.1), expanded into individual prime parts. -/
@[expose]
def fortyParts : List (List ℕ) :=
  [[5,5,5,5,5,5,5,5], [5,5,5,5,7,13], [5,5,5,7,7,11], [5,5,7,23],
   [5,5,11,19], [5,5,13,17], [5,7,7,7,7,7], [5,7,11,17], [5,11,11,13],
   [7,7,7,19], [7,7,13,13], [7,11,11,11], [11,29], [17,23]]

/-- The signed sum after independently phasing a nonvanishing row. -/
@[expose]
def Signed (A : Row) : Prop := rowSum A = -1 ∨ rowSum A = 1

/-- Type J completes to four pentagons. -/
@[expose]
def J (A : Row) : Prop := SplitsIntoCycles 4 5 (completedRow A)

/-- Types X, Y and Z in that order. A negative row is completed with a new
occurrence of one. A positive row already contains the indicated singleton. -/
@[expose]
noncomputable def Mixed (k q s : ℕ) (A : Row) : Prop :=
  ∃ a ∈ roots k, ∃ b ∈ roots k,
    (q = 7 ∧ s = 13 ∧ rowBag (completedRow A) = cycleBag 7 a + cycleBag 13 b) ∨
    (q = 5 ∧ s = 13 ∧ rowBag A = {1} + cycleBag 5 a + cycleBag 13 b) ∨
    (q = 7 ∧ s = 11 ∧ rowBag A = {1} + cycleBag 7 a + cycleBag 11 b)

/-- Type J, X, Y or Z. -/
@[expose]
def RowType (k : ℕ) (A : Row) : Prop := J A ∨ ∃ q s, Mixed k q s A

/-- A base cycle contains the identity. -/
@[expose]
def Base (c : CycleData) : Prop := 1 ∈ cycleBag c.1 c.2

/-- Number of cycles of length q in one splitting. -/
@[expose]
def number (q : ℕ) (L : List CycleData) : ℕ := (L.map Prod.fst).count q

end Order19

open Order19

/-- All prime partitions of forty with parts at least five occur in (24.1),
with each partition displayed once. -/
@[expose]
def PrimePartsOfForty : Prop :=
  fortyParts.length = 14 ∧
    (∀ L ∈ fortyParts, ∀ M ∈ fortyParts, L.Perm M → L = M) ∧ fortyParts.Nodup ∧
    ∀ L : List ℕ, ((∀ q ∈ L, q.Prime ∧ 5 ≤ q) ∧ L.sum = 40) ↔
      ∃ M ∈ fortyParts, L.Perm M

/-- Each nonidentity lag has a prime splitting. One can choose inverse splittings
at opposite lags. Every choice has a length partition from (24.1). -/
@[expose]
def CorrectedPartitionsAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    (∃ R, InverseLags k A B R) ∧
    ∀ t : Time, t ≠ 1 → ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
      ∃ M ∈ fortyParts, (L.map Prod.fst).Perm M

/-- In a Legendre pair, two nonzero sums can be phased to signs. Each signed
row has one of the four types, and a row of sum one contains a one. -/
@[expose]
def SignedRowsAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A ≠ 0 → rowSum B ≠ 0 →
    (∃ a ∈ roots k, ∃ b ∈ roots k, (phase a A, phase b B) ∈ legendrePairs k Time ∧
      Signed (phase a A) ∧ Signed (phase b B)) ∧
    (Signed A → (rowSum A = 1 → ∃ x, A x = 1) ∧ RowType k A) ∧
    (Signed B → (rowSum B = 1 → ∃ x, B x = 1) ∧ RowType k B)

/-- If a row of a Legendre pair is mixed, every prime splitting at a nonzero
lag contains a cycle of its larger prime through one. -/
@[expose]
def LongBaseAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → ∀ t : Time, t ≠ 1 →
      ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
        ∃ c ∈ L, c.1 = s ∧ Base c

/-- In a Legendre pair a mixed row excludes all four companion types.
If both row sums are signs then both rows have type J. -/
@[expose]
def MixedExclusionAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    (∀ q s, Mixed k q s A → RowType k B → False) ∧
    (Signed A → Signed B → J A ∧ J B)

end ConductorDescent.Statements
