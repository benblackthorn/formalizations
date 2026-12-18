module

public import ConductorDescent.Statements.NineteenSplittings

/-!
# The cycle counts in the mixed cases at length nineteen

We sum over all nineteen times with an empty list at the identity. The cost of
the two corrections at each nonidentity lag is recorded separately from the
number of cycles that actually miss one.
-/

public section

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
@[expose]
def MixedRectangleCostsAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → ∀ R, InverseLags k A B R →
    (∀ t : Time, t ≠ 1 → nonbase (R t) ≤ 4 ∧
      (2 ≤ number s (R t) → nonbase (R t) ≤ 2)) ∧
    (q = 7 → 60 ≤ totalNonbase R) ∧
    (q = 5 → 48 ≤ totalNonbase R ∧ 48 + 36 < ∑ t, (R t).length)

/-- Against J the projected sum, trace and second-cycle estimates give
the three upper bounds for X, Y and Z, respectively. -/
@[expose]
def OneMixedCapacityAtNineteen : Prop :=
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
    (s = 11 → T ≤ 13 ∧ 18 + 20 ≤ L ∧ 10 ≤ D ∧ N ≤ 52)

/-- Distinct long primes require both eleven and thirteen at every nonidentity lag.
With a common long prime all its cycles are base. The projected phases
determine the totals and capacities in the printed four-column table. -/
@[expose]
def TwoMixedCapacitiesAtNineteen : Prop :=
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
      CommonCounts q r s R)

/-- The two final rectangle comparisons. In XX the two possibilities for
the marked cycle have different costs. In ZZ either a rectangle lies outside
the subgroup or the absence of fifth components cuts the capacity to 36. -/
@[expose]
def EqualMixedRectanglesAtNineteen : Prop :=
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
        (∀ t, number 5 (R t) = 0 ∧ nonbase (R t) ≤ 2) ∧ totalNonbase R ≤ 36))

end ConductorDescent.Statements
