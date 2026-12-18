module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Projected profiles and their shifts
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

/-- The subset `𝓝ₖ(G)` in which both rows have sum `-1`. -/
@[expose]
def normalizedPairs (k : ℕ) (G : Type u) [Group G] [Fintype G] :
    Set ((G → ℂ) × (G → ℂ)) :=
  {w | w ∈ legendrePairs k G ∧ rowSum w.1 = -1 ∧ rowSum w.2 = -1}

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

/-- Type J completes to four pentagons. -/
@[expose]
def J (A : Row) : Prop := SplitsIntoCycles 4 5 (completedRow A)

/-- A base cycle contains the identity. -/
@[expose]
def Base (c : CycleData) : Prop := 1 ∈ cycleBag c.1 c.2

/-- Number of cycles of length q in one splitting. -/
@[expose]
def number (q : ℕ) (L : List CycleData) : ℕ := (L.map Prod.fst).count q

end Order19

open Order19

end ConductorDescent.Statements

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag cycleBag)

namespace Order19

open scoped Classical

/-- The sum of a function of the projected phases λ over all s-cycles. -/
@[expose]
noncomputable def phaseTotal (k s : ℕ) (R : Lags) (f : ℂ → ℂ) : ℂ :=
  ∑ t, (((R t).filter fun c => c.1 == s).map fun c => f (deletePrimary k s c.2)).sum

end Order19

open Order19

end ConductorDescent.Statements

namespace ConductorDescent.Statements

namespace Order19

open scoped Classical

/-- The projected alphabet is generated by a primitive fifth root. -/
abbrev Digit := Fin 5

/-- One exponent at every site. -/
abbrev Word := Time → Digit

/-- A multiset of exponents at each lag. Only nonzero lags are used. -/
abbrev Profiles := Time → Multiset Digit

/-- At least one of the chosen splittings contains a heptagon. -/
@[expose]
def UsesSeven (R : Lags) : Prop := ∃ t, 0 < number 7 (R t)

/-- Common projected phases of the heptagons that do not contain one. -/
@[expose]
noncomputable def nonbasePhases (k : ℕ) (L : List CycleData) : Multiset ℂ :=
  ↑((L.filter fun c => decide (c.1 = 7 ∧ ¬ Base c)).map fun c => deletePrimary k 7 c.2)

/-- Record each projected nonbase heptagon phase by its exponent. At a lag
without heptagons use each nonzero exponent once. -/
@[expose]
def FromLags (k : ℕ) (R : Lags) (ω : ℂ) (D : Profiles) : Prop :=
  ∀ t, t ≠ 1 →
    (number 7 (R t) = 0 → D t = {1, 2, 3, 4}) ∧
    (0 < number 7 (R t) → (D t).map (fun d => ω ^ d.val) = nonbasePhases k (R t))

/-- A projected exponent word with respect to ω. -/
@[expose]
def Encodes (k : ℕ) (ω : ℂ) (A : Row) (w : Word) : Prop :=
  ∀ x, deletePrimary k 7 (A x) = ω ^ (w x).val

/-- Each digit occurs four times on adjoining one extra zero. -/
@[expose]
def Content (w : Word) : Prop :=
  ∀ d, (Finset.univ.filter fun x => w x = d).card + (if d = 0 then 1 else 0) = 4

/-- The 38 actual products in their five exponent bins. -/
@[expose]
def N (w v : Word) (t : Time) (d : Digit) : ℕ :=
  (Finset.univ.filter fun x => w x - w (x * t) = d).card +
  (Finset.univ.filter fun x => v x - v (x * t) = d).card

/-- The count identities of (24.3) with the cardinality and support of D. -/
@[expose]
def Fits (w v : Word) (D : Profiles) : Prop :=
  ∀ t, t ≠ 1 → (D t).card = 4 ∧ 0 ∉ D t ∧ N w v t 0 = 6 ∧
    ∀ j : Digit, j ≠ 0 → N w v t j = 1 + 7 * (D t).count j

/-- A symmetric profile consists of two opposite pairs, possibly repeated. -/
@[expose]
def Symmetric (U : Multiset Digit) : Prop := ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ U = {a, -a, b, -b}

/-- The alternative to two opposite pairs for four nonzero digits summing to zero. -/
@[expose]
def Asymmetric (U : Multiset Digit) : Prop := ∃ a, a ≠ 0 ∧ U = {a, a, a, 2 * a}

/-- Distance to zero on the pentagon. -/
@[expose]
def distance (d : Digit) : ℕ := if d = 0 then 0 else if d = 1 ∨ d = 4 then 1 else 2

/-- The sum of distances from the chosen centre, with multiplicities. -/
@[expose]
def cost (w v : Word) (t : Time) (a : Digit) : ℕ :=
  ∑ j, N w v t j * distance (j - a)

/-- The extra charge paid by a sum equal to the specified letter. -/
@[expose]
def charge (d a : Digit) : ℕ := if d = a then 2 else 0

end Order19

open Order19

/-- Deleting seven preserves both row sums and makes the sum of the projected
heptagon phases zero. A mixed splitting has one base pentagon and one base
heptagon. The other four heptagons project to primitive fifth roots. -/
theorem seven_phases_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R →
      rowSum (deletePrimary k 7 ∘ A) = -1 ∧ rowSum (deletePrimary k 7 ∘ B) = -1 ∧
      phaseTotal k 7 R id = 0 ∧
      ∀ t, 0 < number 7 (R t) →
        number 5 (R t) = 1 ∧ number 7 (R t) = 5 ∧
        (∀ c ∈ R t, c.1 = 5 → Base c) ∧
        (nonbasePhases k (R t)).card = 4 ∧
        ∀ z ∈ nonbasePhases k (R t), IsPrimitiveRoot z 5 := by
  sorry

/-- One mixed lag forces every projected ratio in either row to be a fifth root. -/
theorem projected_ratios_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R → UsesSeven R →
      ∀ x y, deletePrimary k 7 (A x) * star (deletePrimary k 7 (A y)) ∈ roots 5 ∧
        deletePrimary k 7 (B x) * star (deletePrimary k 7 (B y)) ∈ roots 5 := by
  sorry

/-- For any choice of primitive root the projected rows and projected heptagons
give the actual multiplicities of (24.3). -/
theorem profile_counts_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R → UsesSeven R →
    ∀ ω : ℂ, IsPrimitiveRoot ω 5 →
      (∃ w v D, Encodes k ω A w ∧ Encodes k ω B v ∧ FromLags k R ω D) ∧
      ∀ w v D, Encodes k ω A w → Encodes k ω B v → FromLags k R ω D →
        Content w ∧ Content v ∧ Fits w v D := by
  sorry

/-- Telescoping gives zero exponent sum. The two shapes and the inversion law
follow for every pair of words satisfying the profile counts. -/
theorem profile_shapes_at_nineteen :
  (∀ U : Multiset Digit, U.card = 4 → 0 ∉ U → U.sum = 0 →
    Symmetric U ∨ Asymmetric U) ∧
  ∀ w v D, Fits w v D → ∀ t, t ≠ 1 →
    (D t).sum = 0 ∧ (Symmetric (D t) ∨ Asymmetric (D t)) ∧
    D t⁻¹ = (D t).map Neg.neg := by
  sorry

/-- Pointwise inequalities and their sums over both words, including the two
possible adjacent sums in the exceptional case of (24.4). -/
theorem three_step_inequalities_at_nineteen :
  (∀ x y z : Digit,
    distance (x + y - 2) ≤ distance (x - 1) + distance (y - 1) ∧
    (x + y + z = 2 → distance (x - 1) + distance (y - 1) + distance (z - 1) < 3 →
      ({x, y, z} : Multiset Digit) = {1, 1, 0} ∧ (x + y = 1 ∨ y + z = 1)) ∧
    distance (x + y + z - 3) + charge (x + y + z) 2 ≤
      distance (x - 1) + distance (y - 1) + distance (z - 1) +
        charge (x + y) 1 + charge (y + z) 1) ∧
  ∀ w v : Word, ∀ t, cost w v (t ^ 2) 2 ≤ 2 * cost w v t 1 ∧
    cost w v (t ^ 3) 3 + 2 * N w v (t ^ 3) 2 ≤ 3 * cost w v t 1 + 4 * N w v (t ^ 2) 1 := by
  sorry

/-- The two possible double-step profiles at a normalized asymmetric lag.
The three-step bound 58 is strictly less than the symmetric value 60. -/
theorem asymmetric_costs_at_nineteen :
  ∀ w v D, Fits w v D → ∀ t, t ≠ 1 →
    (Symmetric (D t) → cost w v t 3 + 2 * N w v t 2 = 60) ∧
    (D t = {1, 1, 1, 2} →
      cost w v t 1 = 18 ∧ cost w v (t ^ 2) 2 ≤ 36 ∧
      cost w v (t ^ 2) 2 = 16 + 7 * ((D (t ^ 2)).map (fun d => distance (d - 2))).sum ∧
      (D (t ^ 2) = {2, 2, 3, 3} ∨ D (t ^ 2) = {2, 2, 2, 4}) ∧
      N w v (t ^ 2) 1 = 1 ∧
      cost w v (t ^ 3) 3 + 2 * N w v (t ^ 3) 2 ≤ 3 * cost w v t 1 + 4 * N w v (t ^ 2) 1 ∧
      3 * cost w v t 1 + 4 * N w v (t ^ 2) 1 = 58) := by
  sorry

/-- Tripling propagates asymmetry. Doubling an asymmetric profile whose double
is asymmetric doubles the exponents. The ninth doubling contradicts reversal. -/
theorem tripling_at_nineteen :
  (∀ x : ZMod 19, x ≠ 0 → ∃ i : Fin 18, x = 3 ^ i.val) ∧
  (2 : ZMod 19) ^ 9 = -1 ∧ (2 : Digit) ^ 9 = 2 ∧
  ∀ w v D, Fits w v D →
    (∀ t, t ≠ 1 → Asymmetric (D t) →
      Asymmetric (D (t ^ 3)) ∧
      (Asymmetric (D (t ^ 2)) → D (t ^ 2) = (D t).map (fun d => 2 * d)) ∧
      ∀ u, u ≠ 1 → Asymmetric (D u) ∧ D (u ^ 2) = (D u).map (fun d => 2 * d)) ∧
    ∀ t, t ≠ 1 → Symmetric (D t) := by
  sorry

end ConductorDescent.Statements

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
theorem symmetric_circulants_at_nineteen :
  ∀ w v D, Content w → Content v → Fits w v D → (∀ t, t ≠ 1 → Symmetric (D t)) →
    ∀ ω : ℂ, IsPrimitiveRoot ω 5 → ∃ Y, SignedCirculant Y ∧
      (∀ t, t ≠ 1 → pooled ω w v t = 7 * (1 + ((D t).map (fun d => ω ^ d.val)).sum)) ∧
      (∀ t, pooled ω w v t = (correctedKernel Y t : ℂ) ∧
        pooled (ω ^ 2) w v t = (correctedKernel (-Y) t : ℂ)) ∧
      (∑ t, correctedKernel Y t) = 40 ∧ (∑ t, correctedKernel (-Y) t) = 40 ∧
      Positive (correctedKernel Y) ∧ Positive (correctedKernel (-Y)) := by
  sorry

/-- The two positive forms bound Y² and Y⁴. A nonzero signed row under
this bound would have exactly four nonzero entries. -/
theorem circulant_bounds_at_nineteen :
  ∀ Y, SignedCirculant Y →
    (Positive (correctedKernel Y) → Positive (correctedKernel (-Y)) → SquareBound Y) ∧
    squareRow Y 1 = ((Finset.univ.filter fun t => Y t ≠ 0).card : ℤ) ∧
    4 ∣ squareRow Y 1 ∧
    (SquareBound Y →
      (∀ x : Time → ℝ, 49 * ∑ t, (applyReal Y (applyReal Y x) t) ^ 2 ≤
        320 * ∑ t, (applyReal Y x t) ^ 2) ∧
      ((∃ t, Y t ≠ 0) → squareRow Y 1 = 4 ∧ ∃ a b, FourEntries Y a b)) := by
  sorry

/-- The exact square formula, collision restrictions and fourth moment.
For an inverse pair at a, the choices b = ±3a and 3b = ±a are disjoint. -/
theorem fourth_moment_at_nineteen :
  ∀ Y a b, FourEntries Y a b →
    (∀ t, squareRow Y t = (if t = 1 then 4 else 0) + doubled a b t - 2 * crossed a b t) ∧
    ((∃ t, doubled a b t ≠ 0 ∧ crossed a b t ≠ 0) →
      b = a ^ 3 ∨ b = (a ^ 3)⁻¹ ∨ a = b ^ 3 ∨ a = (b ^ 3)⁻¹) ∧
    ¬ ((b = a ^ 3 ∨ b = (a ^ 3)⁻¹) ∧ (a = b ^ 3 ∨ a = (b ^ 3)⁻¹)) ∧
    (∑ t, doubled a b t * crossed a b t) ≤ 2 ∧
    28 ≤ ∑ t, (squareRow Y t) ^ 2 ∧
    (SquareBound Y → 49 * (∑ t, (squareRow Y t) ^ 2) ≤ 1280) ∧ 1280 < 49 * (28 : ℤ) := by
  sorry

/-- The square bound forces the signed circulant to vanish. Every admissible
profile contains one of each nonzero digit. -/
theorem uniform_profiles_at_nineteen :
  (∀ Y, SignedCirculant Y → SquareBound Y → ∀ t, Y t = 0) ∧
  ∀ w v D, Content w → Content v → Fits w v D → ∀ t, t ≠ 1 → D t = {1, 2, 3, 4} := by
  sorry

/-- The five heptagons become seven pentagons upon deletion. Deletion and
subsequent primary projection preserve all the required splittings, yielding
a normalized pair in the original fifth-primary alphabet. -/
theorem pentagon_projection_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R →
      let δ := deletePrimary k 7
      let π := primaryProjection k 5
      (∀ t, 0 < number 7 (R t) → deletedSevens k (R t) = (7 : ℕ) • cycleBag 5 1) ∧
      AllPentagons (δ ∘ A) (δ ∘ B) ∧
      AllPentagons (π ∘ δ ∘ A) (π ∘ δ ∘ B) ∧
      0 < k.factorization 5 ∧
      (π ∘ δ ∘ A, π ∘ δ ∘ B) ∈ normalizedPairs (5 ^ k.factorization 5) Time := by
  sorry

end ConductorDescent.Statements
