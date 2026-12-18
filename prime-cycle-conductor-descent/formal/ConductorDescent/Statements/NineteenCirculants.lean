module

public import ConductorDescent.Statements.NineteenProfiles

/-!
# The two real embeddings and the fourth moment at nineteen

A circulant is specified by its first row. The entry in row s and column t
is the value at s⁻¹t. Positivity and the square bound are stated on all real
vectors. The fourth moment is an integer.
-/

public section

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (cycleBag)

namespace Order19

/-- Corrected sum at a lag, including the two added ones. -/
@[expose]
noncomputable def pooled (ω : ℂ) (w v : Word) (t : Time) : ℂ :=
  2 + ∑ d : Digit, (N w v t d : ℂ) * ω ^ d.val

/-- First row of an integer symmetric circulant with zero diagonal, zero row
sum and off-diagonal entries in the set of three signs. -/
@[expose]
def SignedCirculant (Y : Time → ℤ) : Prop :=
  Y 1 = 0 ∧ (∑ t, Y t) = 0 ∧
    ∀ t, Y t⁻¹ = Y t ∧ (Y t = 0 ∨ Y t = 1 ∨ Y t = -1)

/-- First row of 40 I + 7 √5 Y. -/
@[expose]
noncomputable def correctedKernel (Y : Time → ℤ) (t : Time) : ℝ :=
  (if t = 1 then 40 else 0) + 7 * Real.sqrt 5 * Y t

/-- Positivity of a real circulant in the sense of quadratic forms. -/
@[expose]
def Positive (u : Time → ℝ) : Prop :=
  ∀ x : Time → ℝ, 0 ≤ ∑ s, ∑ t, x s * u (s⁻¹ * t) * x t

/-- Apply an integer circulant to a real column. -/
@[expose]
noncomputable def applyReal (Y : Time → ℤ) (v : Time → ℝ) (s : Time) : ℝ :=
  ∑ t, v t * Y (s⁻¹ * t)

/-- The upper bound on the square, after clearing 49. -/
@[expose]
def SquareBound (Y : Time → ℤ) : Prop :=
  ∀ v : Time → ℝ, 49 * ∑ t, (applyReal Y v t) ^ 2 ≤ 320 * ∑ t, (v t) ^ 2

/-- Autocorrelation of the row, giving the first row of the square when symmetric. -/
@[expose]
def squareRow (Y : Time → ℤ) (s : Time) : ℤ := ∑ t, Y t * Y (s⁻¹ * t)

/-- A nonzero signed row with two inverse pairs in its support. -/
@[expose]
def FourEntries (Y : Time → ℤ) (a b : Time) : Prop :=
  SignedCirculant Y ∧ {t | Y t = 1} = ({a, a⁻¹} : Set Time) ∧
    {t | Y t = -1} = ({b, b⁻¹} : Set Time)

/-- Unit weights at a prescribed pair of inverse sites, counted with multiplicity. -/
@[expose]
def inverseSites (a t : Time) : ℤ :=
  (if t = a then 1 else 0) + (if t = a⁻¹ then 1 else 0)

/-- Doubled sites in the squared four-entry row. -/
@[expose]
def doubled (a b t : Time) : ℤ := inverseSites (a ^ 2) t + inverseSites (b ^ 2) t

/-- The four positions ±a ±b in additive time notation. -/
@[expose]
def crossed (a b t : Time) : ℤ := inverseSites (a * b) t + inverseSites (a * b⁻¹) t

/-- The completed rows and corrected lists have their required fifth-cycle
splittings, with no restriction on the alphabet. -/
@[expose]
def AllPentagons (A B : Row) : Prop :=
  J A ∧ J B ∧ ∀ t, t ≠ 1 → SplitsIntoCycles 8 5 (correctedList A B t)

/-- The union of the heptagons, with multiplicities preserved upon deletion. -/
@[expose]
noncomputable def deletedSevens (k : ℕ) (L : List CycleData) : Multiset ℂ :=
  ((L.filter fun c => c.1 == 7).map fun c => (cycleBag c.1 c.2).map (deletePrimary k 7)).sum

end Order19

open Order19

/-- The corrected matrices at ω and ω² are the two real embeddings. Both
have row sum 40 and are positive semidefinite. -/
@[expose]
def SymmetricCirculantsAtNineteen : Prop :=
  ∀ w v D, Content w → Content v → Fits w v D → (∀ t, t ≠ 1 → Symmetric (D t)) →
    ∀ ω : ℂ, IsPrimitiveRoot ω 5 → ∃ Y, SignedCirculant Y ∧
      (∀ t, t ≠ 1 → pooled ω w v t = 7 * (1 + ((D t).map (fun d => ω ^ d.val)).sum)) ∧
      (∀ t, pooled ω w v t = (correctedKernel Y t : ℂ) ∧
        pooled (ω ^ 2) w v t = (correctedKernel (-Y) t : ℂ)) ∧
      (∑ t, correctedKernel Y t) = 40 ∧ (∑ t, correctedKernel (-Y) t) = 40 ∧
      Positive (correctedKernel Y) ∧ Positive (correctedKernel (-Y))

/-- The two positive forms bound Y² and Y⁴. A nonzero signed row under
this bound would have exactly four nonzero entries. -/
@[expose]
def CirculantBoundsAtNineteen : Prop :=
  ∀ Y, SignedCirculant Y →
    (Positive (correctedKernel Y) → Positive (correctedKernel (-Y)) → SquareBound Y) ∧
    squareRow Y 1 = ((Finset.univ.filter fun t => Y t ≠ 0).card : ℤ) ∧
    4 ∣ squareRow Y 1 ∧
    (SquareBound Y →
      (∀ x : Time → ℝ, 49 * ∑ t, (applyReal Y (applyReal Y x) t) ^ 2 ≤
        320 * ∑ t, (applyReal Y x t) ^ 2) ∧
      ((∃ t, Y t ≠ 0) → squareRow Y 1 = 4 ∧ ∃ a b, FourEntries Y a b))

/-- The exact square formula, collision restrictions and fourth moment.
For an inverse pair at a, the choices b = ±3a and 3b = ±a are disjoint. -/
@[expose]
def FourthMomentAtNineteen : Prop :=
  ∀ Y a b, FourEntries Y a b →
    (∀ t, squareRow Y t = (if t = 1 then 4 else 0) + doubled a b t - 2 * crossed a b t) ∧
    ((∃ t, doubled a b t ≠ 0 ∧ crossed a b t ≠ 0) →
      b = a ^ 3 ∨ b = (a ^ 3)⁻¹ ∨ a = b ^ 3 ∨ a = (b ^ 3)⁻¹) ∧
    ¬ ((b = a ^ 3 ∨ b = (a ^ 3)⁻¹) ∧ (a = b ^ 3 ∨ a = (b ^ 3)⁻¹)) ∧
    (∑ t, doubled a b t * crossed a b t) ≤ 2 ∧
    28 ≤ ∑ t, (squareRow Y t) ^ 2 ∧
    (SquareBound Y → 49 * (∑ t, (squareRow Y t) ^ 2) ≤ 1280) ∧ 1280 < 49 * (28 : ℤ)

/-- The square bound forces the signed circulant to vanish. Every admissible
profile contains one of each nonzero digit. -/
@[expose]
def UniformProfilesAtNineteen : Prop :=
  (∀ Y, SignedCirculant Y → SquareBound Y → ∀ t, Y t = 0) ∧
  ∀ w v D, Content w → Content v → Fits w v D → ∀ t, t ≠ 1 → D t = {1, 2, 3, 4}

/-- The five heptagons become seven pentagons upon deletion. Deletion and
subsequent primary projection preserve all the required splittings, yielding
a normalized pair in the original fifth-primary alphabet. -/
@[expose]
def PentagonProjectionAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R →
      let δ := deletePrimary k 7
      let π := primaryProjection k 5
      (∀ t, 0 < number 7 (R t) → deletedSevens k (R t) = (7 : ℕ) • cycleBag 5 1) ∧
      AllPentagons (δ ∘ A) (δ ∘ B) ∧
      AllPentagons (π ∘ δ ∘ A) (π ∘ δ ∘ B) ∧
      0 < k.factorization 5 ∧
      (π ∘ δ ∘ A, π ∘ δ ∘ B) ∈ normalizedPairs (5 ^ k.factorization 5) Time

end ConductorDescent.Statements
