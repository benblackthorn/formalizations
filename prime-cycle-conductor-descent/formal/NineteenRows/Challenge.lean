module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Row types and block labels at order nineteen
-/

public section

namespace ConductorDescent

universe u

variable {G : Type u}

/-- The alphabet `μₖ` of complex `k`th roots of unity. -/
@[expose]
def roots (k : ℕ) : Set ℂ := {z | z ^ k = 1}

/-- A row over `μₖ` takes all its values in that alphabet. -/
@[expose]
def IsRow (k : ℕ) (W : G → ℂ) : Prop := ∀ x, W x ∈ roots k

/-- The sum of the entries of a row. -/
@[expose]
noncomputable def rowSum [Fintype G] (W : G → ℂ) : ℂ := ∑ x, W x

/-- Multiplication of all entries by one complex number. -/
@[expose]
def phase (a : ℂ) (W : G → ℂ) : G → ℂ := fun x => a * W x

/-- The autocorrelation at right lag `t`, conjugating the entry at `x * t`. -/
@[expose]
noncomputable def autocorrelation [Group G] [Fintype G] (W : G → ℂ) (t : G) : ℂ :=
  ∑ x, W x * star (W (x * t))

/-- The set `𝓛ₖ(G)` of ordered Legendre pairs over `μₖ`. -/
@[expose]
def legendrePairs (k : ℕ) (G : Type u) [Group G] [Fintype G] :
    Set ((G → ℂ) × (G → ℂ)) :=
  {w | IsRow k w.1 ∧ IsRow k w.2 ∧
    ∀ t : G, t ≠ 1 → autocorrelation w.1 t + autocorrelation w.2 t = -2}

end ConductorDescent

namespace ConductorDescent

/-- The cyclic group `Cₙ` in multiplicative notation, so `x * t` is the site `x + t`. -/
abbrev CyclicTime (n : ℕ) := Multiplicative (ZMod n)

end ConductorDescent

namespace ConductorDescent.Boundary

universe u

/-- The standard generator of `μₖ` for positive `k`. -/
@[expose]
noncomputable def root (k : ℕ) : ℂ := Complex.exp (((2 : ℕ) : ℂ) * Real.pi * Complex.I / (k : ℂ))

/-- The multiset of entries, retaining every repetition. -/
@[expose]
noncomputable def rowBag {I : Type u} [Fintype I] (A : I → ℂ) : Multiset ℂ :=
  Finset.univ.val.map A

/-- The `q`th roots translated by the multiplier `θ`. -/
@[expose]
noncomputable def cycleBag (q : ℕ) (θ : ℂ) : Multiset ℂ :=
  rowBag (fun i : Fin q => θ * root q ^ i.val)

end ConductorDescent.Boundary

namespace ConductorDescent

universe u

/-- Adjoin one occurrence of `1` to the row, at the new index `none`. -/
@[expose]
def completedRow {G : Type u} (W : G → ℂ) : Option G → ℂ :=
  fun x => x.elim 1 W

/-- Pool the two rows' products at right lag `t`, adjoining two occurrences of `1`. -/
@[expose]
def correctedList {G : Type u} [Group G] (A B : G → ℂ) (t : G) :
    Option G ⊕ Option G → ℂ :=
  Sum.elim (completedRow fun x => A x * star (A (x * t)))
    (completedRow fun x => B x * star (B (x * t)))

/-- A partition into `h` cycles of length `r` uses each occurrence exactly once.
Each cycle has its own phase of modulus one and one copy of each rotated root. -/
@[expose]
def SplitsIntoCycles {ι : Type u} (h r : ℕ) (W : ι → ℂ) : Prop :=
  ∃ c : Fin h → ℂ, (∀ i, ‖c i‖ = 1) ∧
    ∃ e : (Fin h × ↥(roots r)) ≃ ι, ∀ i z, W (e (i, z)) = c i * (z : ℂ)

end ConductorDescent

namespace ConductorDescent

universe u

/-- For a prime divisor `r` of a positive `k`, project onto the roots of
`r`-power order. The exponent is zero modulo `b` and one modulo `d`. -/
@[expose]
noncomputable def primaryProjection (k r : ℕ) (z : ℂ) : ℂ :=
  let d := r ^ k.factorization r
  let b := k / d
  z ^ (b * ((b : ZMod d)⁻¹).val)

end ConductorDescent

namespace ConductorDescent

/-- Average powers over units modulo `k`. For a `k`th root this gives its normalized trace. -/
@[expose]
noncomputable def normalizedTrace (k : ℕ) [NeZero k] (z : ℂ) : ℂ :=
  (∑ a : (ZMod k)ˣ, z ^ (a : ZMod k).val) / (Nat.totient k : ℂ)

end ConductorDescent

namespace ConductorDescent

open Boundary (rowBag cycleBag)

universe u

open scoped Classical

/-- The first coordinate is the length, the second is a root on the cycle. -/
abbrev CycleData := ℕ × ℂ

/-- A list of prime cycles covering the given multiset, with repetitions. -/
@[expose]
def Decomposes (k : ℕ) (X : Multiset ℂ) (L : List CycleData) : Prop :=
  (∀ c ∈ L, c.1.Prime ∧ c.1 ∣ k ∧ c.2 ∈ roots k) ∧ X = (L.map fun c => cycleBag c.1 c.2).sum

/-- The projection that forgets only the q-primary component of a letter. -/
@[expose]
noncomputable def deletePrimary (k q : ℕ) (z : ℂ) : ℂ := z * star (primaryProjection k q z)

end ConductorDescent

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
theorem prime_parts_of_forty :
  fortyParts.length = 14 ∧
    (∀ L ∈ fortyParts, ∀ M ∈ fortyParts, L.Perm M → L = M) ∧ fortyParts.Nodup ∧
    ∀ L : List ℕ, ((∀ q ∈ L, q.Prime ∧ 5 ≤ q) ∧ L.sum = 40) ↔
      ∃ M ∈ fortyParts, L.Perm M := by
  sorry

/-- Each nonidentity lag has a prime splitting. One can choose inverse splittings
at opposite lags. Every choice has a length partition from (24.1). -/
theorem corrected_partitions_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    (∃ R, InverseLags k A B R) ∧
    ∀ t : Time, t ≠ 1 → ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
      ∃ M ∈ fortyParts, (L.map Prod.fst).Perm M := by
  sorry

/-- In a Legendre pair, two nonzero sums can be phased to signs. Each signed
row has one of the four types, and a row of sum one contains a one. -/
theorem signed_rows_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A ≠ 0 → rowSum B ≠ 0 →
    (∃ a ∈ roots k, ∃ b ∈ roots k, (phase a A, phase b B) ∈ legendrePairs k Time ∧
      Signed (phase a A) ∧ Signed (phase b B)) ∧
    (Signed A → (rowSum A = 1 → ∃ x, A x = 1) ∧ RowType k A) ∧
    (Signed B → (rowSum B = 1 → ∃ x, B x = 1) ∧ RowType k B) := by
  sorry

/-- If a row of a Legendre pair is mixed, every prime splitting at a nonzero
lag contains a cycle of its larger prime through one. -/
theorem long_base_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → ∀ t : Time, t ≠ 1 →
      ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
        ∃ c ∈ L, c.1 = s ∧ Base c := by
  sorry

/-- In a Legendre pair a mixed row excludes all four companion types.
If both row sums are signs then both rows have type J. -/
theorem mixed_exclusion_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    (∀ q s, Mixed k q s A → RowType k B → False) ∧
    (Signed A → Signed B → J A ∧ J B) := by
  sorry

end ConductorDescent.Statements

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag cycleBag)

namespace Order19

open scoped Classical

/-- Number of cycles in a splitting which do not contain one. -/
@[expose]
noncomputable def nonbase (L : List CycleData) : ℕ := L.countP fun c => decide (¬ Base c)

/-- Count nonbase cycles over all lags, including the empty list in `InverseLags`. -/
@[expose]
noncomputable def totalNonbase (R : Lags) : ℕ := ∑ t, nonbase (R t)

/-- The total Lₛ of cycles of length s. -/
@[expose]
def totalLengthCount (s : ℕ) (R : Lags) : ℕ := ∑ t, number s (R t)

/-- Number of lags with at least two cycles of length s. -/
@[expose]
def repeatedLags (s : ℕ) (R : Lags) : ℕ :=
  (Finset.univ.filter fun t => 2 ≤ number s (R t)).card

/-- The sum of a function of the projected phases λ over all s-cycles. -/
@[expose]
noncomputable def phaseTotal (k s : ℕ) (R : Lags) (f : ℂ → ℂ) : ℂ :=
  ∑ t, (((R t).filter fun c => c.1 == s).map fun c => f (deletePrimary k s c.2)).sum

/-- Deleting the `s`-primary part changes the row sum by `s * η`, where `η` is a letter. -/
@[expose]
noncomputable def Collapsed (k s : ℕ) (A : Row) (η : ℂ) : Prop :=
  η ∈ roots k ∧ rowSum (deletePrimary k s ∘ A) = rowSum A + s * η

/-- The aggregate counts in the four columns XX, XY, YY and ZZ.
The two orientations of XY give the same bounds. -/
@[expose]
noncomputable def CommonCounts (q r s : ℕ) (R : Lags) : Prop :=
  let L := totalLengthCount s R
  let N := totalNonbase R
  (q = 7 → r = 7 → s = 13 → L = 22 ∧ N ≤ 64) ∧
  (q ≠ r → L = 26 ∧ N ≤ 56) ∧
  (q = 5 → r = 5 → L = 30 ∧ N ≤ 48) ∧
  (s = 11 → L = 26 ∧ N ≤ 64)

end Order19

open Order19

/-- Bounds at one lag and the one-direction rectangle costs in types X, Y and Z.
For Y even the capacity obtained by reserving only the 36 corrections exceeds 48. -/
theorem mixed_rectangle_costs_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → ∀ R, InverseLags k A B R →
    (∀ t : Time, t ≠ 1 → nonbase (R t) ≤ 4 ∧
      (2 ≤ number s (R t) → nonbase (R t) ≤ 2)) ∧
    (q = 7 → 60 ≤ totalNonbase R) ∧
    (q = 5 → 48 ≤ totalNonbase R ∧ 48 + 36 < ∑ t, (R t).length) := by
  sorry

/-- Against J the projected sum, trace and second-cycle estimates give
the three upper bounds for X, Y and Z, respectively. -/
theorem one_mixed_capacity_at_nineteen :
  ∀ (k : ℕ) [NeZero k], Odd k → 5 = k.minFac →
    ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → J B → ∀ R, InverseLags k A B R →
    let T := (phaseTotal k s R (normalizedTrace k)).re
    let L := totalLengthCount s R
    let D := repeatedLags s R
    let N := totalNonbase R
    rowSum (deletePrimary k s ∘ B) = rowSum B ∧
    (∃ η, Collapsed k s A η ∧ phaseTotal k s R id = s + rowSum A * (η + star η)) ∧
    (q = 7 → s = 13 → 2 * T ≤ 27 ∧ 18 + 18 ≤ L ∧ 18 ≤ D ∧ N ≤ 36) ∧
    (q = 5 → T ≤ 15 ∧ 18 + 12 ≤ L ∧ 12 ≤ D ∧ N ≤ 48 ∧
      (∑ t, (R t).length) ≤ 48 + 36) ∧
    (s = 11 → T ≤ 13 ∧ 18 + 20 ≤ L ∧ 10 ≤ D ∧ N ≤ 52) := by
  sorry

/-- Distinct long primes require both eleven and thirteen at every nonidentity lag.
With a common long prime all its cycles are base. The projected phases
determine the totals and capacities in the printed four-column table. -/
theorem two_mixed_capacities_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s r u, Mixed k q s A → Mixed k r u B → ∀ R, InverseLags k A B R →
    (s ≠ u → (∀ t : Time, t ≠ 1 → 1 ≤ number 11 (R t) ∧ 1 ≤ number 13 (R t)) ∧
      totalNonbase R ≤ 36) ∧
    (s = u → (∀ t, ∀ c ∈ R t, c.1 = s → Base c) ∧
      (∃ η θ, Collapsed k s A η ∧ Collapsed k s B θ ∧
        (totalLengthCount s R : ℝ) =
          2 * (s : ℝ) + 2 * (rowSum A * η + rowSum B * θ).re ∧
        (rowSum A = rowSum B → η = 1 ∧ θ = 1) ∧
        (rowSum A ≠ rowSum B → (rowSum A * η + rowSum B * θ).re = 0)) ∧
      CommonCounts q r s R) := by
  sorry

/-- The two final rectangle comparisons. In XX the two possibilities for
the marked cycle have different costs. In ZZ either a rectangle lies outside
the subgroup or the absence of fifth components cuts the capacity to 36. -/
theorem equal_mixed_rectangles_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ R, InverseLags k A B R →
    (Mixed k 7 13 B → ∀ a ∈ roots k, ∀ b ∈ roots k,
      rowBag (completedRow A) = cycleBag 7 a + cycleBag 13 b →
      (1 ∈ cycleBag 13 b → 66 ≤ totalNonbase R) ∧
      (1 ∈ cycleBag 7 a → 72 ≤ totalNonbase R)) ∧
    (Mixed k 7 11 A → Mixed k 7 11 B →
      (∀ a ∈ roots k, ∀ b ∈ roots k, rowBag A = {1} + cycleBag 7 a + cycleBag 11 b →
        (a * star b) ^ 77 ≠ 1 → 76 ≤ totalNonbase R) ∧
      (totalNonbase R ≤ 64 →
        ∀ x, primaryProjection k 5 (A x) = 1 ∧ primaryProjection k 5 (B x) = 1) ∧
      ((∀ x, primaryProjection k 5 (A x) = 1 ∧ primaryProjection k 5 (B x) = 1) →
        (∀ t, number 5 (R t) = 0 ∧ nonbase (R t) ≤ 2) ∧ totalNonbase R ≤ 36)) := by
  sorry

end ConductorDescent.Statements

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag cycleBag)

namespace Order19

open scoped Classical

/-- Independent enumerations of the two completed rows by four pentagons. -/
structure Display (A B : Row) where
  /-- One phase for each block in each row. -/
  c : Bool → Fin 4 → ℂ
  /-- The fifth-root letter within the block specifies the occurrence. -/
  e : Bool → (Fin 4 × ↥(roots 5)) ≃ Option Time
  /-- Every phase has modulus one. -/
  unit : ∀ b i, ‖c b i‖ = 1
  /-- Each occurrence has its block phase times the indicated fifth root. -/
  entry : ∀ b i z, completedRow (if b then B else A) (e b (i, z)) = c b i * (z : ℂ)

/-- A directed edge specifies the row, the source block and the target block. -/
abbrev Edge := Bool × Fin 4 × Fin 4

/-- The 24 directed edges, excluding loops. -/
@[expose]
def edges : Finset Edge := Finset.univ ×ˢ Finset.univ.offDiag

/-- The label of a directed block pair, written multiplicatively. -/
@[expose]
noncomputable def label {A B : Row} (H : Display A B) (e : Edge) : ℂ :=
  H.c e.1 e.2.1 ^ 5 * star (H.c e.1 e.2.2 ^ 5)

/-- Number of actual crossings along the specified edge at right lag t. -/
@[expose]
noncomputable def crossings {A B : Row} (H : Display A B) (e : Edge) (t : Time) : ℕ :=
  (Finset.univ.filter fun x : Time =>
    ((H.e e.1).symm (some x)).1 = e.2.1 ∧
    ((H.e e.1).symm (some (x * t))).1 = e.2.2).card

/-- Some lag list contains a cycle of length `q` at least eleven. -/
@[expose]
def LongPrime (R : Lags) (q : ℕ) : Prop := 11 ≤ q ∧ ∃ t, 0 < number q (R t)

/-- A directed nonidentity label on the q-subgroup supplied by a single edge
and unused, in either direction, by every other prime above five. -/
@[expose]
def Single {A B : Row} (H : Display A B) (R : Lags) (q : ℕ) (e : Edge) : Prop :=
  let z := label H e
  e ∈ edges ∧ z ≠ 1 ∧ z ^ q = 1 ∧
    (∀ f ∈ edges, label H f = z → f = e) ∧
    ∀ t, ∀ c ∈ R t, 5 < c.1 → c.1 ≠ q →
      ∀ w ∈ cycleBag c.1 c.2, w ^ 5 ≠ z ∧ w ^ 5 ≠ star z

/-- Count qualifying inverse classes without counting the two directions twice. -/
@[expose]
noncomputable def singleClasses {A B : Row} (H : Display A B) (R : Lags) (q : ℕ) :
    Finset (Finset ℂ) :=
  (edges.filter (Single H R q)).image fun e => {label H e, star (label H e)}

/-- Number of pentagons carrying the indicated directed label. -/
@[expose]
noncomputable def pentagonsAt (L : List CycleData) (z : ℂ) : ℕ :=
  L.countP fun c => decide (c.1 = 5 ∧ c.2 ^ 5 = z)

/-- A cycle above five uses its subgroup in the quotient precisely when all
its projected letters belong to that subgroup. -/
@[expose]
def SubgroupCycle (c : CycleData) : Prop := ∀ w ∈ cycleBag c.1 c.2, (w ^ 5) ^ c.1 = 1

/-- The number of directed edges carrying a nonidentity label on the q-subgroup. -/
@[expose]
noncomputable def directedOn {A B : Row} (H : Display A B) (q : ℕ) : ℕ :=
  (edges.filter fun e => label H e ≠ 1 ∧ label H e ^ q = 1).card

/-- Directed overlap of two sets of physical sites. -/
@[expose]
def overlap (U V : Finset Time) (t : Time) : ℕ := (U.filter fun x => x * t ∈ V).card

end Order19

open Order19
open scoped Classical

/-- A four-set has nonvanishing Fourier transform and cancels from all the
overlaps. Two disjoint five-sets cannot have inverse-symmetric overlaps modulo five. -/
theorem block_overlaps_at_nineteen :
  (∀ U : Finset Time, U.card = 4 →
    (∀ χ : Time →* ℂ, ∑ x ∈ U, χ x ≠ 0) ∧
    ∀ V W : Finset Time, (∀ t, overlap U V t = overlap U W t) → V = W) ∧
  ∀ U V : Finset Time, U.card = 5 → V.card = 5 → Disjoint U V →
    ¬ ∀ t, overlap U V t⁻¹ % 5 = overlap U V t % 5 := by
  sorry

/-- At most 25 directed labels occur. A prime at least eleven requires another
prime above five at the same lag and uses its own subgroup in the quotient. -/
theorem long_cycle_labels_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R →
      (insert 1 (edges.image (label H))).card ≤ 25 ∧
      (∀ t, ∀ w ∈ rowBag (correctedList A B t), w ^ 5 ∈ insert 1 (edges.image (label H))) ∧
      ∀ t, ∀ c ∈ R t, 11 ≤ c.1 →
        (∃ d ∈ R t, 5 < d.1 ∧ d.1 ≠ c.1) ∧
        (fun w : ℂ => w ^ 5) '' {w | w ∈ cycleBag c.1 c.2} = roots c.1 := by
  sorry

/-- The exact count in (24.2) and its consequences. Each qualifying edge meets
the marked block, and at most two inverse classes qualify for the same q. -/
theorem single_edge_counts_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R → ∀ q, LongPrime R q →
      (∀ t, number q (R t⁻¹) = number q (R t)) ∧
      (∀ e, Single H R q e →
        (∀ t, crossings H e t = number q (R t) + 5 * pentagonsAt (R t) (label H e)) ∧
        (((H.e e.1).symm none).1 = e.2.1 ∨ ((H.e e.1).symm none).1 = e.2.2) ∧
        ∀ t, pentagonsAt (R t) (label H e) = 0) ∧
      (singleClasses H R q).card ≤ 2 := by
  sorry

/-- The label count forces at least three qualifying classes. The two bounds on
the directed edge count are twice the bounds seven and six on unordered edges. -/
theorem forced_edges_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R → ∀ q, LongPrime R q →
      let allBase := ∀ t, ∀ c ∈ R t, 5 < c.1 → SubgroupCycle c
      (allBase → directedOn H q ≤ 14) ∧ (¬ allBase → directedOn H q ≤ 12) ∧
      3 ≤ (singleClasses H R q).card := by
  sorry

/-- If both rows of a Legendre pair have type J, every prime splitting at a
nonzero lag has eight pentagons or one pentagon and five heptagons. -/
theorem two_lag_partitions_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ t : Time, t ≠ 1 → ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
      (L.map Prod.fst).Perm [5,5,5,5,5,5,5,5] ∨ (L.map Prod.fst).Perm [5,7,7,7,7,7] := by
  sorry

end ConductorDescent.Statements
