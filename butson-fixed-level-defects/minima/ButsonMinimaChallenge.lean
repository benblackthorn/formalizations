module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The first real and rational defect gap
At order six the smallest exact level with a gap is eight. Order minimality uses two
classification results stated as hypotheses below. The separate order-eight count
is over the 143 supplied tables, without a completeness assumption. -/

public section

section

noncomputable section
namespace BHT11Amplify
open scoped ComplexConjugate

variable {I J : Type}

/-- Tensor product with the first matrix on the outer indices. -/
@[expose] def product (K : Matrix I I ℂ) (H : Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun i j => K i.1 j.1 * H i.2 j.2

variable [Fintype I]

/-- Unit-modulus entries and mutually orthogonal rows of squared norm equal to the order. -/
@[expose] def hadamard (A : Matrix I I ℂ) : Prop :=
  (∀ i j, A i j * conj (A i j) = 1) ∧
  (∀ i, (∑ j, A i j * conj (A i j)) = (Fintype.card I : ℂ)) ∧
  ∀ i k, i ≠ k → (∑ j, A i j * conj (A k j)) = 0

/-- Dimension of the full tangent span over a field embedded in the complex numbers. -/
@[expose] def full {F : Type} [Field F] (σ : F →+* ℂ) (A : Matrix I I ℂ) : ℕ :=
  Module.finrank F ↥(Submodule.span F {X : Matrix I I F |
    ∀ i k, i ≠ k →
      (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) = 0})

/-- Full dimension of the rational phase solutions. -/
@[expose] def rational (A : Matrix I I ℂ) : ℕ := full (Rat.castHom ℂ) A

/-- Excess of the real tangent dimension over the rational one. -/
@[expose] def gap (A : Matrix I I ℂ) : ℕ := full Complex.ofRealHom A - rational A

/-- The tensor gap dominates the sum of each factor's gap times the other's rational dimension. -/
@[expose] def statement : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    (K : Matrix S S ℂ) (H : Matrix T T ℂ),
    hadamard K → hadamard H →
    gap (product K H) ≥ rational K * gap H + rational H * gap K

end BHT11Amplify
end
end

section

noncomputable section
namespace Butson.SheetMeasure.CurveRows
open scoped ComplexConjugate

variable {I : Type} (H : Matrix I I ℂ)

/-- Positive root orders attainable after independent row and column phases. -/
@[expose] def attainable : Set ℕ := {k | 0 < k ∧ ∃ r c : I → ℂ,
    (∀ i, r i * conj (r i) = 1) ∧ (∀ j, c j * conj (c j) = 1) ∧
    ∀ i j, (r i * H i j * c j)^k = 1}

/-- Subspace with the chosen row and column fixed at zero velocity. -/
@[expose] def anchored {ι : Type*} (K : Type*) [Field K] (a : ι) : Submodule K (Matrix ι ι K) :=
  Submodule.span K {M | (∀ i, M i a = 0) ∧ ∀ j, M a j = 0}

variable {K : Type} [Fintype I] [Field K]

/-- Span of solutions to the ordered linearized row equations over the embedded field. -/
@[expose] def rows (σ : K →+* ℂ) (H : Matrix I I ℂ) : Submodule K (Matrix I I K) :=
  Submodule.span K {X | ∀ i k, i ≠ k →
    (∑ j : I, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Dimensions after fixing the marked axes, real first and rational second. -/
@[expose] noncomputable def defects (H : Matrix I I ℂ) (a : I) : ℕ × ℕ :=
  (Module.finrank ℝ ↥(rows Complex.ofRealHom H ⊓ anchored ℝ a),
   Module.finrank ℚ ↥(rows (Rat.castHom ℂ) H ⊓ anchored ℚ a))

end Butson.SheetMeasure.CurveRows
end
end

section

noncomputable section
namespace BHT11Levels
open BHT11Amplify
export Butson.SheetMeasure.CurveRows (attainable)

/-- Universal equality of full real and rational defects for the chosen root alphabet. -/
@[expose] def equalAt (q : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (H : Matrix I I ℂ),
    (∀ i j, H i j ^ q = 1) → hadamard H →
    full Complex.ofRealHom H = rational H

/-- The five candidate alphabet sizes for universal equality. -/
@[expose] def exceptional (q : ℕ) : Prop :=
  q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6

/-- Two level residues followed by a word over a prime divisor of the level. -/
abbrev Axis (q p r : ℕ) := (ZMod q × ZMod q) × (Fin r → ZMod p)

/-- Exact-level family with the seed lower bound and eventual gap comparable to squared order. -/
@[expose] def witness (q p C R : ℕ) [NeZero q] [pn : NeZero p]
    (X : ∀ r : ℕ, Matrix (Axis q p r) (Axis q p r) ℂ) : Prop :=
  Nat.totient q * (Nat.totient q - 3) ≤ gap (X 0) ∧
  ∀ r : ℕ,
    Fintype.card (Axis q p r) = q^2 * p^r ∧
    (∀ i j, X r i j ^ q = 1) ∧ hadamard (X r) ∧
    IsLeast (attainable (X r)) q ∧
    (R ≤ r → (q^2 * p^r)^2 ≤ C * gap (X r) ∧
      gap (X r) ≤ C * (q^2 * p^r)^2)

/-- Theorem 11 gives the equality classification and quadratic gaps at nonexceptional levels. -/
@[expose] def earlier (q : ℕ) [NeZero q] : Prop :=
  (equalAt q ↔ exceptional q) ∧
  (¬ exceptional q →
    ∃ C R : ℕ, 0 < C ∧ ∀ (p : ℕ) (pp : p.Prime), p ∣ q →
      ∃ X : ∀ r : ℕ, Matrix (Axis q p r) (Axis q p r) ℂ,
        witness (pn := ⟨pp.ne_zero⟩) q p C R X)

end BHT11Levels
end
end

section

noncomputable section
namespace BHMainRelative
open BHT11Amplify (full rational hadamard)
open BHT11Levels (attainable exceptional)
open scoped Classical ComplexConjugate

/-- All orders at the stated least level. There is no further denominator
    restriction on the full ratio. -/
@[expose] def shares (k : ℕ) : Set ℝ :=
  {x | ∃ (I : Type) (f : Fintype I) (_ne : Nonempty I) (H : Matrix I I ℂ),
    letI := f
    (hadamard H ∧ IsLeast (attainable H) k) ∧
      x = (rational H : ℝ) / (full Complex.ofRealHom H : ℝ)}

/-- Defect over the embedded coefficient field with row `a` and column `b` fixed. -/
@[expose] def cut {I K : Type} [Fintype I] [Field K] (σ : K →+* ℂ)
    (H : Matrix I I ℂ) (a b : I) : ℕ :=
  Module.finrank K ↥(Submodule.span K {X : Matrix I I K |
    (∀ i t, i ≠ t →
      (∑ j, H i j * conj (H t j) * (σ (X i j) - σ (X t j))) = 0) ∧
    (∀ j, X a j = 0) ∧ ∀ i, X i b = 0})

/-- The real denominator must be positive at these same two axes. -/
@[expose] def dephased (k : ℕ) : Set ℝ :=
  {x | ∃ (I : Type) (f : Fintype I) (_ne : Nonempty I) (H : Matrix I I ℂ) (a b : I),
    letI := f
    (hadamard H ∧ IsLeast (attainable H) k) ∧
      0 < (cut Complex.ofRealHom H a b : ℝ) ∧
      x = (cut (Rat.castHom ℂ) H a b : ℝ) / (cut Complex.ofRealHom H a b : ℝ)}

/-- The straight phase path itself, not just its derivative, must stay
    Hadamard on an open interval about zero. -/
@[expose] def smallStraight (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (f : Fintype I) (_ne : Nonempty I) (H : Matrix I I ℂ),
      letI := f
      (hadamard H ∧ IsLeast (attainable H) k) ∧
      (Module.finrank ℝ ↥(Submodule.span ℝ {X : Matrix I I ℝ |
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
          hadamard (Matrix.of fun i j =>
            H i j * Complex.exp (Complex.I * (t : ℂ) * (X i j : ℂ)))}) : ℝ) /
        (full Complex.ofRealHom H : ℝ) < ε

/-- Theorem A gives the infima at each level and bounds the span of straight velocities. -/
@[expose] def claim : Prop :=
  ∀ k : ℕ, 0 < k →
    sInf (shares k) = (if exceptional k then 1 else 0) ∧
    (2 ≤ k → sInf (dephased k) = (if exceptional k then 1 else 0)) ∧
    (k = 1 → dephased k = ∅) ∧
    (¬ exceptional k → smallStraight k)

end BHMainRelative
end
end

section

/- Names keep the arithmetic side conditions of numerals stable when the
   statements are read together or as separate modules. -/
namespace Butson.DisplayNumerals

scoped instance (priority := high) digit2 : Nat.AtLeastTwo 2 := inferInstance
scoped instance (priority := high) digit3 : Nat.AtLeastTwo 3 := inferInstance
scoped instance (priority := high) digit4 : Nat.AtLeastTwo 4 := inferInstance
scoped instance (priority := high) digit6 : Nat.AtLeastTwo 6 := inferInstance
scoped instance (priority := high) digit10 : Nat.AtLeastTwo 10 := inferInstance
scoped instance (priority := high) digit25 : Nat.AtLeastTwo 25 := inferInstance
scoped instance (priority := high) digit663552 : Nat.AtLeastTwo 663552 := inferInstance
scoped instance (priority := high) digit6635520 : Nat.AtLeastTwo 6635520 := inferInstance
scoped instance (priority := high) mod5 : @NeZero ℕ Zero.ofOfNat0 5 := inferInstance
scoped instance (priority := high) mod6 : @NeZero ℕ Zero.ofOfNat0 6 := inferInstance
attribute [local instance high] instPowNat
scoped instance (priority := high) pow2 (r : ℕ) : @NeZero ℕ Zero.ofOfNat0 (2 ^ r) := inferInstance

end Butson.DisplayNumerals
end

section

open scoped Butson.DisplayNumerals

noncomputable section
namespace BHPrintedPair.P8

/-- The complex exponential at the positive angle `2π / q`. -/
@[expose] def positive (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

/-- The real-valued order of the bare six-letter power. -/
@[expose] def N (r : ℕ) : ℝ := 6^r

open scoped BigOperators ComplexConjugate

variable {I K : Type} [Fintype I] [Field K]

/-- Ordered tangent equations for distinct rows, over the specified scalar field. -/
@[expose] def rows (σ : K →+* ℂ) (H : Matrix I I ℂ) : Set (Matrix I I K) :=
  {X | ∀ i k, i ≠ k →
    (∑ j : I, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Row-equation solutions vanishing along the distinguished row and column. -/
@[expose] def atFirst (σ : K →+* ℂ) (H : Matrix I I ℂ) (o : I) : Set (Matrix I I K) :=
  {X | X ∈ rows σ H ∧ (∀ i, X i o = 0) ∧ ∀ j, X o j = 0}

/-- Dimension over the coefficient field of the span of all row-equation solutions. -/
@[expose] def fullRank (σ : K →+* ℂ) (H : Matrix I I ℂ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (rows σ H))

end BHPrintedPair.P8
end
end

/-! The shared ordered six-by-six exponent display for Propositions 7 and 8. -/

section

open scoped Butson.DisplayNumerals

namespace BHP7Quadratic

/-- Six exponents modulo eight in the column order of equation (1). -/
@[expose] def line (a b c d e f : ZMod 8) (j : Fin 6) : ZMod 8 :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

end BHP7Quadratic

namespace BHPrintedPair.P8

/-- An exponent row of the order-six seed, indexed from zero. -/
@[expose] def digitRow (a b c d e f : ZMod 8) (j : Fin 6) : ZMod 8 :=
  BHP7Quadratic.line a b c d e f j

/-- The six exponent rows of equation (1) in their displayed order. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := fun i =>
  match i.val with
  | 0 => digitRow 0 0 0 0 0 0
  | 1 => digitRow 0 0 2 4 4 6
  | 2 => digitRow 0 2 6 1 5 4
  | 3 => digitRow 0 4 3 7 1 5
  | 4 => digitRow 0 4 7 5 3 1
  | _ => digitRow 0 6 4 3 7 2

end BHPrintedPair.P8

namespace Butson.EightGap.Spin.Digits.Six

/-- Exponents of the eighth-root seed for the exact pivot calculation. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := BHPrintedPair.P8.table

end Butson.EightGap.Spin.Digits.Six

namespace BHP7Quadratic

/-- Exponents of the eighth-root seed for the quadratic defect gap. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := Butson.EightGap.Spin.Digits.Six.table

end BHP7Quadratic

namespace BHP8Eighth

/-- Exponents of the eighth-root seed in the ordinary tensor calculation. -/
@[expose] def table : Fin 6 → Fin 6 → ZMod 8 := BHP7Quadratic.table

end BHP8Eighth
end

section

/-! The same ordered eighth-root array and single-clock powers for Proposition 8. -/
noncomputable section

namespace BHPrintedPair.P8
open Filter
open scoped Real Topology ComplexConjugate

/-- A labelled order-six array in its entrywise product space. -/
abbrev Seed := Fin 6 → Fin 6 → ℂ

/-- A word of six-valued indices for an ordinary tensor power. -/
abbrev Word (r : ℕ) := Fin r → Fin 6
/-- A tensor word with one extra Fourier coordinate. -/
abbrev WithClock (q r : ℕ) := Word r × ZMod q

/-- Eighth-root seed of equation (1) at the positive primitive root. -/
@[expose] def base : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => positive 8 ^ (table i j).val

/-- Ordinary tensor power of the order-six seed. -/
@[expose] def power (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun i j => ∏ n : Fin r, base (i n) (j n)

/-- Attach one order-`q` Fourier matrix to the entire tensor power. -/
@[expose] def attached (q r : ℕ) : Matrix (WithClock q r) (WithClock q r) ℂ :=
  Matrix.of fun x y => power r x.1 y.1 * positive q ^ (x.2*y.2).val

end BHPrintedPair.P8
end
end

/-! Order and level minimality at the opening example. Only the two
classification statements are external inputs. Orders are positive, with
the row and column used for dephasing chosen independently. -/

section

noncomputable section

namespace BHMinimality

open BHT11Amplify (full rational hadamard gap)
open BHT11Levels (attainable)
open BHMainRelative (cut)
open BHPrintedPair.P8 (positive base)
open scoped ComplexConjugate

/-- Fourier matrix using the positive primitive root. -/
@[expose] def primeMatrix (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun i j => positive p ^ (i * j).val

/-- Independent bijections of the two axes and row and column phases. -/
@[expose] def Monomial {I J : Type} (H : Matrix I I ℂ) (A : Matrix J J ℂ) : Prop :=
  ∃ (e f : I ≃ J) (r c : I → ℂ), (∀ i, r i * conj (r i) = 1) ∧
    (∀ j, c j * conj (c j) = 1) ∧ ∀ i j, H i j = r i * A (e i) (f j) * c j

/-- The dephased order-four family, including the real points. -/
@[expose] def family (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1,1,1,1],![1,c,-1,-c],![1,-1,1,-1],![1,-c,-1,c]]

/-- Classification of the orders two through four used from Craigen, Theorem 1. -/
@[expose] def craigen : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    (Fintype.card I = 2 → Monomial H (primeMatrix 2)) ∧
    (Fintype.card I = 3 → Monomial H (primeMatrix 3)) ∧
    (Fintype.card I = 4 → ∃ c : ℂ, c * conj c = 1 ∧ Monomial H (family c))

/-- Classification of order five used from Haagerup, also
Matolcsi, Ruzsa and Weiner, Proposition 2.1. -/
@[expose] def haagerup : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    Fintype.card I = 5 → Monomial H (primeMatrix 5)

/-- No gap, for the full tangent and for every choice of the two marked axes. -/
@[expose] def EqualRanks {I : Type} [Fintype I] (H : Matrix I I ℂ) : Prop :=
  full Complex.ofRealHom H = rational H ∧
    ∀ a b, cut Complex.ofRealHom H a b = cut (Rat.castHom ℂ) H a b

/-- The row coefficients, after removing a nonzero scalar, are rational
linear combinations of 1 and c. -/
@[expose] def fourRows : Prop :=
  ∀ c : ℂ, c * conj c = 1 → ∀ i k : Fin 4, i ≠ k →
    ∃ (a : ℂ) (L M : Fin 4 → ℚ), a ≠ 0 ∧ ∀ j,
      family c i j * conj (family c k j) = a * ((L j : ℂ) + c * (M j : ℂ))

/-- Prime Fourier matrices have zero dephased defects over both fields. -/
@[expose] def primeFourier : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    cut Complex.ofRealHom (primeMatrix p) a b = 0 ∧
      cut (Rat.castHom ℂ) (primeMatrix p) a b = 0

/-- A vanishing sum of p-th roots has length divisible by the prime p. -/
@[expose] def primeLength : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {I : Type} [Fintype I] (z : I → ℂ),
    (∀ j, z j ^ p = 1) → (∑ j, z j) = 0 → p ∣ Fintype.card I

/-- The two small prime alphabets are impossible at order six, even after
rephasing. Every smaller attainable level forces equal defects. -/
@[expose] def smallLevels : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    Fintype.card I = 6 →
    5 ∉ attainable H ∧ 7 ∉ attainable H ∧ ∀ k ∈ attainable H, k < 8 → EqualRanks H

/-- Order six and exact level eight at order six are both attained by (1). -/
@[expose] def witness : Prop :=
  hadamard base ∧ IsLeast (attainable base) 8 ∧ gap base = 3

/-- The least exact level giving a strict gap at order six. -/
@[expose] def leastLevel : Prop :=
  IsLeast {k : ℕ | ∃ H : Matrix (Fin 6) (Fin 6) ℂ,
    hadamard H ∧ IsLeast (attainable H) k ∧ 0 < gap H} 8

/-- No complex Hadamard of positive order below six has unequal defects,
and six is the least positive order with a strict gap. -/
@[expose] def leastOrder : Prop :=
  (∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    Fintype.card I < 6 → EqualRanks H) ∧
  IsLeast {n : ℕ | 0 < n ∧ ∃ H : Matrix (Fin n) (Fin n) ℂ,
    hadamard H ∧ 0 < gap H} 6

/-- Only order minimality uses the cited classifications. -/
@[expose] def claim : Prop :=
  fourRows ∧ (∀ c : ℂ, c * conj c = 1 → EqualRanks (family c)) ∧
    primeFourier ∧ primeLength ∧ smallLevels ∧ witness ∧ leastLevel ∧
    (craigen → haagerup → leastOrder)

end BHMinimality
end
end

/-! Order-eight catalogue data in the order of BH-8-8.txt from
Lampio, Östergård and Szöllősi, Dataset for Orderly Generation of Butson Hadamard Matrices,
https://doi.org/10.5281/zenodo.2585766 (data under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
Each 64-digit octal numeral reproduces the digits after the six-character
header. The theorem checks these supplied representatives. The external
classification of monomial equivalence classes is separate. -/

section

noncomputable section
namespace BHCatalogue

open BHPrintedPair.P8 (positive atFirst)
open Butson.SheetMeasure.CurveRows (attainable)

/-- One exponent table with its exact level and the two dephased dimensions. -/
structure Entry where
  /-- The 64 exponents as a row-major, zero-padded octal number. -/
  word : ℕ
  /-- Least positive order allowed after rephasing. -/
  level : ℕ
  /-- Real dephased dimension. -/
  real : ℕ
  /-- Rational dephased dimension. -/
  rational : ℕ

/-- Recover a digit, reading rows and columns in increasing order from zero. -/
@[expose] def decode (word : ℕ) (i j : Fin 8) : ZMod 8 :=
  ((word / 8 ^ (63 - (8 * i.val + j.val))) : ℕ)

/-- The matrix over the positive primitive eighth root, with the supplied labels. -/
@[expose] def Entry.array (a : Entry) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => positive 8 ^ (decode a.word i j).val

/-- The complete claim about one representative and its two dimensions. -/
@[expose] def Valid (a : Entry) : Prop :=
  BHT11Amplify.hadamard a.array ∧
    (∀ i, a.array i 0 = 1) ∧ (∀ j, a.array 0 j = 1) ∧
    (∀ i j, a.array i j ^ 8 = 1) ∧
    IsLeast (attainable a.array) a.level ∧
    Module.finrank ℝ ↥(Submodule.span ℝ (atFirst Complex.ofRealHom a.array 0)) = a.real ∧
    Module.finrank ℚ ↥(Submodule.span ℚ (atFirst (Rat.castHom ℂ) a.array 0)) = a.rational ∧
    a.rational ≤ a.real ∧ a.real - a.rational ≤ 5 ∧ (a.rational < a.real → a.level = 8)

/-- Records 1 through 13 in the deposit. -/
@[expose] def rows001To013 : List Entry :=
  [⟨0o0000000000004444004400440044440004040404040440400440044004404004, 2, 21, 21⟩,
   ⟨0o0000000000004444004400440044440004040404040440400440155104405115, 8, 15, 15⟩,
   ⟨0o0000000000004444004400440044440004040404040440400440266204406226, 4, 15, 15⟩,
   ⟨0o0000000000004444004400440044440004040415040440510440045104404015, 8, 15, 15⟩,
   ⟨0o0000000000004444004400440044440004040415040440510440156204405126, 8, 10, 10⟩,
   ⟨0o0000000000004444004400440044440004040415040440510440267304406237, 8, 10, 10⟩,
   ⟨0o0000000000004444004400440044440004040415040440510440370404407340, 8, 11, 11⟩,
   ⟨0o0000000000004444004400440044440004040426040440620440046204404026, 4, 15, 15⟩,
   ⟨0o0000000000004444004400440044440004040426040440620440157304405137, 8, 10, 10⟩,
   ⟨0o0000000000004444004400440044440004040426040440620440260404406240, 4, 11, 11⟩,
   ⟨0o0000000000004444004400440044440004040426040440620440371504407351, 8, 10, 10⟩,
   ⟨0o0000000000004444004400440044440004040437040440730440261504406251, 8, 10, 10⟩,
   ⟨0o0000000000004444004400440044440004040437040440730440372604407362, 8, 10, 10⟩]

/-- Records 14 through 26 in the deposit. -/
@[expose] def rows014To026 : List Entry :=
  [⟨0o0000000000004444004400440044440004041515040451510440155104405115, 8, 13, 13⟩,
   ⟨0o0000000000004444004400440044440004041515040451510440266204406226, 8, 11, 11⟩,
   ⟨0o0000000000004444004400440044440004041515040451510440377304407337, 8, 11, 11⟩,
   ⟨0o0000000000004444004400440044440004041515041551620440155104515126, 8, 7, 7⟩,
   ⟨0o0000000000004444004400440044440004041515042651730440155104625137, 8, 7, 7⟩,
   ⟨0o0000000000004444004400440044440004041526040451620440156204405126, 8, 11, 11⟩,
   ⟨0o0000000000004444004400440044440004041526040451620440267304406237, 8, 9, 9⟩,
   ⟨0o0000000000004444004400440044440004041526041551730440156204515137, 8, 7, 7⟩,
   ⟨0o0000000000004444004400440044440004041526041562620440512604512662, 8, 7, 7⟩,
   ⟨0o0000000000004444004400440044440004041526042651040440156204625140, 8, 8, 7⟩,
   ⟨0o0000000000004444004400440044440004041537040451730440157304405137, 8, 11, 11⟩,
   ⟨0o0000000000004444004400440044440004041537040451730440371504407351, 8, 11, 9⟩,
   ⟨0o0000000000004444004400440044440004041537041562730440513704512673, 8, 7, 7⟩]

/-- Records 27 through 39 in the deposit. -/
@[expose] def rows027To039 : List Entry :=
  [⟨0o0000000000004444004400440044440004041537042651150440157304625151, 8, 7, 7⟩,
   ⟨0o0000000000004444004400440044440004042626040462620440266204406226, 4, 13, 13⟩,
   ⟨0o0000000000004444004400440044440004042626041562730440266204516237, 8, 7, 7⟩,
   ⟨0o0000000000004444004400440044440004042626042604620440622604624062, 4, 7, 7⟩,
   ⟨0o0000000000004444004400440044440004042637042604730440623704624073, 8, 8, 7⟩,
   ⟨0o0000000000004444004400440044440004152637041562730451267304516237, 8, 9, 9⟩,
   ⟨0o0000000000004444004400440044440004152637043762150451267304736251, 8, 11, 7⟩,
   ⟨0o0000000000004444004400440145450104040404041551400451154005414105, 8, 9, 9⟩,
   ⟨0o0000000000004444004400440145450104040404042662400462264005414105, 8, 9, 9⟩,
   ⟨0o0000000000004444004400440246460204040404042662400462264006424206, 4, 9, 9⟩,
   ⟨0o0000000000004444004401450044450104041515040451510440165204405216, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450044450104041515040451510440276304406327, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450044450104041652040452160440262604406262, 8, 7, 7⟩]

/-- Records 40 through 52 in the deposit. -/
@[expose] def rows040To052 : List Entry :=
  [⟨0o0000000000004444004401450044450104041652040452160440373704407373, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450044450104042626040462620440276304406327, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450044450104150404041540400451054104514105, 8, 9, 9⟩,
   ⟨0o0000000000004444004401450044450104150404041540400451165204515216, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450044450104150404041540400451276304516327, 8, 6, 6⟩,
   ⟨0o0000000000004444004401450044450104150541041541050451151504515151, 8, 9, 9⟩,
   ⟨0o0000000000004444004401450044450104150541041541050451262604516262, 8, 7, 6⟩,
   ⟨0o0000000000004444004401450044450104150541041541050451373704517373, 8, 7, 6⟩,
   ⟨0o0000000000004444004401450044450104151652041552160451373704517373, 8, 6, 6⟩,
   ⟨0o0000000000004444004401450044450104152626041562620451276304516327, 8, 5, 5⟩,
   ⟨0o0000000000004444004401450044450104152626041562620451307404517430, 8, 5, 5⟩,
   ⟨0o0000000000004444004401450044450104152763041563270451373704517373, 8, 5, 5⟩,
   ⟨0o0000000000004444004401450044450104260404042640400462054104624105, 8, 9, 9⟩]

/-- Records 53 through 65 in the deposit. -/
@[expose] def rows053To065 : List Entry :=
  [⟨0o0000000000004444004401450044450104260404042640400462165204625216, 8, 6, 6⟩,
   ⟨0o0000000000004444004401450044450104260404042640400462276304626327, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450044450104260404042640400462307404627430, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450044450104260541042641050462373704627373, 8, 6, 6⟩,
   ⟨0o0000000000004444004401450044450104261515042651510462165204625216, 8, 5, 5⟩,
   ⟨0o0000000000004444004401450044450104261515042651510462307404627430, 8, 5, 5⟩,
   ⟨0o0000000000004444004401450145460204041515040451510440054105414206, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450145460204042626040462620440054105414206, 8, 6, 6⟩,
   ⟨0o0000000000004444004401450145460204043737040473730440054105414206, 8, 7, 6⟩,
   ⟨0o0000000000004444004401450145551104041515040451510440410505411551, 8, 9, 9⟩,
   ⟨0o0000000000004444004401450145551104042626040462620440410505411551, 8, 7, 7⟩,
   ⟨0o0000000000004444004401450246470304042626040462620440054106424307, 8, 7, 6⟩,
   ⟨0o0000000000004444004401450246470304043737040473730440054106424307, 8, 6, 6⟩]

/-- Records 66 through 78 in the deposit. -/
@[expose] def rows066To078 : List Entry :=
  [⟨0o0000000000004444004402460044460204041515040451510440175304405317, 8, 7, 7⟩,
   ⟨0o0000000000004444004402460044460204041515040451510440206404406420, 8, 8, 7⟩,
   ⟨0o0000000000004444004402460044460204041515040451510440317504407531, 8, 7, 7⟩,
   ⟨0o0000000000004444004402460044460204042064040464200440262604406262, 4, 7, 7⟩,
   ⟨0o0000000000004444004402460044460204042064040464200440373704407373, 8, 8, 7⟩,
   ⟨0o0000000000004444004402460044460204152064041564200451262604516262, 8, 5, 5⟩,
   ⟨0o0000000000004444004402460044460204152064041564200451373704517373, 8, 5, 5⟩,
   ⟨0o0000000000004444004402460044460204260404042640400462064204624206, 4, 9, 9⟩,
   ⟨0o0000000000004444004402460044460204260404042640400462175304625317, 8, 7, 6⟩,
   ⟨0o0000000000004444004402460044460204260404042640400462206404626420, 4, 9, 9⟩,
   ⟨0o0000000000004444004402460044460204261515042651510462175304625317, 8, 5, 5⟩,
   ⟨0o0000000000004444004402460044460204261515042651510462317504627531, 8, 5, 5⟩,
   ⟨0o0000000000004444004402460145470304041515040451510440064205414307, 8, 6, 6⟩]

/-- Records 79 through 91 in the deposit. -/
@[expose] def rows079To091 : List Entry :=
  [⟨0o0000000000004444004402460145470304042626040462620440064205414307, 8, 7, 7⟩,
   ⟨0o0000000000004444004402460145470304043737040473730440064205414307, 8, 7, 6⟩,
   ⟨0o0000000000004444004402460145561204043737040473730440420605411652, 8, 6, 6⟩,
   ⟨0o0000000000004444004402460246400404042626040462620440064206424400, 4, 9, 9⟩,
   ⟨0o0000000000004444004411550044551104042626040462620440377304407337, 8, 9, 9⟩,
   ⟨0o0000000000004444004411550044551104042626041562730440266204516237, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104042626042604620440622604624062, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104042637041562040440267304516240, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104042637041573730440623704513773, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104042637042604730440623704624073, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104150415041540510451156204515126, 8, 9, 7⟩,
   ⟨0o0000000000004444004411550044551104150415041540510451267304516237, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104150415041540510451370404517340, 8, 5, 5⟩]

/-- Records 92 through 104 in the deposit. -/
@[expose] def rows092To104 : List Entry :=
  [⟨0o0000000000004444004411550044551104150415043740730451045104734037, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104150415043762510451401504732651, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104150426041540620451157304515137, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104150426041540620451260404516240, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104150426042651620451402604621562, 8, 9, 5⟩,
   ⟨0o0000000000004444004411550044551104150437041540730451372604517362, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104150437042651730451403704621573, 8, 7, 5⟩,
   ⟨0o0000000000004444004411550044551104150437043762730451403704732673, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104151537041551730451371504517351, 8, 7, 6⟩,
   ⟨0o0000000000004444004411550044551104260426042640620462157304625137, 8, 9, 5⟩,
   ⟨0o0000000000004444004411550044551104260426042640620462260404626240, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550044551104260426042640620462371504627351, 8, 5, 5⟩,
   ⟨0o0000000000004444004411550145561204041515041562510451265105415216, 8, 5, 4⟩]

/-- Records 105 through 117 in the deposit. -/
@[expose] def rows105To117 : List Entry :=
  [⟨0o0000000000004444004411550145561204041515042673510462375105415216, 8, 5, 4⟩,
   ⟨0o0000000000004444004411550246571304041515042673510462375106425317, 8, 5, 4⟩,
   ⟨0o0000000000004444004411550246571304042626040462620440155106425317, 8, 5, 5⟩,
   ⟨0o0000000000004444004412560044561204150541041541050451262604516262, 8, 9, 5⟩,
   ⟨0o0000000000004444004412560044561204150541041541050451373704517373, 8, 7, 5⟩,
   ⟨0o0000000000004444004412560044561204260541042641050462373704627373, 8, 5, 5⟩,
   ⟨0o0000000000004444004413570044571304042626040462620440317504407531, 8, 11, 7⟩,
   ⟨0o0000000000004444004413570044571304260642042642060462151504625151, 8, 9, 5⟩,
   ⟨0o0000000000004444004413570044571304260642042642060462373704627373, 8, 9, 5⟩,
   ⟨0o0000000000004444004413570246511504042626040462620440175306425511, 8, 5, 5⟩,
   ⟨0o0000000000004444004422660044662204150415041540510451267304516237, 8, 9, 5⟩,
   ⟨0o0000000000004444004422660044662204150415043762510451401504732651, 8, 9, 5⟩,
   ⟨0o0000000000004444004422660044662204150426041540620451260404516240, 8, 5, 5⟩]

/-- Records 118 through 130 in the deposit. -/
@[expose] def rows118To130 : List Entry :=
  [⟨0o0000000000004444004422660044662204150437041540730451261504516251, 8, 5, 5⟩,
   ⟨0o0000000000004444004422660044662204150437043762730451403704732673, 8, 9, 5⟩,
   ⟨0o0000000000004444004422660044662204260426042640620462260404626240, 4, 9, 9⟩,
   ⟨0o0000000000004444004422660044662204261537042651730462371504627351, 8, 5, 5⟩,
   ⟨0o0000000000004444004422660246062404042662042662400462620406424620, 4, 5, 5⟩,
   ⟨0o0000000000004444014501450374370404377403045150410514154007434307, 8, 5, 5⟩,
   ⟨0o0000000000004444014503470154370404157403045170430514374005414307, 8, 5, 5⟩,
   ⟨0o0000000000004444014503470154370404267513046271530514374005414307, 8, 5, 4⟩,
   ⟨0o0000000000004444014503470154370404377623047372630514374005414307, 8, 9, 4⟩,
   ⟨0o0000000000004444014503470264371504267513046271530541430706243751, 8, 7, 4⟩,
   ⟨0o0000000000004444014503470374673204373726045173040514437007432763, 8, 5, 2⟩,
   ⟨0o0000000000004444014523670264062404266204046262400541276306244620, 8, 5, 5⟩,
   ⟨0o0000000000004444014523670374512604371625045172630514376207436521, 8, 5, 2⟩]

/-- Records 131 through 143 in the deposit. -/
@[expose] def rows131To143 : List Entry :=
  [⟨0o0000000000004444024602460264260404266402046260420624264006424206, 4, 11, 11⟩,
   ⟨0o0000000000014445004401540045451104151625041652620451155104525116, 8, 5, 4⟩,
   ⟨0o0000000000014445004401540045451104262736042763730462266204636227, 8, 5, 4⟩,
   ⟨0o0000000000014445004402640045462104262046042764030462266204636227, 8, 5, 4⟩,
   ⟨0o0000000000014445014512650374501404162652045162510542162607355411, 8, 5, 2⟩,
   ⟨0o0000000000014445014604520375473104374307045201460514051407434073, 8, 5, 4⟩,
   ⟨0o0000000000014445024602460264260404276403046260420625264106434207, 8, 5, 5⟩,
   ⟨0o0000000000024446004402640046462204202664042662260462640204642040, 4, 5, 5⟩,
   ⟨0o0000000000024446014501450374370404317405045150410516154207454301, 8, 9, 4⟩,
   ⟨0o0000000000024446014512650374501404172653045162510543162707365412, 8, 5, 2⟩,
   ⟨0o0000000000114455004526140054624104264062043704370463227604726623, 8, 7, 4⟩,
   ⟨0o0000000000134457015156240357144004152615042062640564521107441053, 8, 3, 3⟩,
   ⟨0o0000000000134457015267340367254104264026043104750574631207452163, 8, 7, 2⟩]

/-- All 143 supplied tables and computed dimensions in file order. -/
@[expose] def catalogue : List Entry :=
  rows001To013 ++ rows014To026 ++ rows027To039 ++ rows040To052 ++
    rows053To065 ++ rows066To078 ++ rows079To091 ++ rows092To104 ++
    rows105To117 ++ rows118To130 ++ rows131To143

end BHCatalogue
end
end

section
noncomputable section
namespace BHCatalogue

/-- Physical verification for each entry, with the gap histogram, the counts
at exact levels two, four and eight, and the total number of strict gaps. -/
@[expose] def catalogueClaim : Prop :=
  catalogue.length = 143 ∧
    (∀ a ∈ catalogue, Valid a) ∧
    [0,1,2,3,4,5].map (fun g => catalogue.countP fun a => a.real - a.rational == g) =
      [101,19,4,6,10,3] ∧
    [2,4,8].map (fun d => catalogue.countP fun a => a.level == d) = [1,14,128] ∧
    (catalogue.countP fun a => decide (a.rational < a.real)) = 42

end BHCatalogue
end
end

noncomputable section
namespace BHGeometry

open BHMinimality
/-- Equalities in smaller examples, the forbidden levels and the exact witness. -/
@[expose] def level : Prop :=
  fourRows ∧ (∀ c : ℂ, c * star c = 1 → EqualRanks (family c)) ∧
  primeFourier ∧ primeLength ∧ smallLevels ∧ witness ∧ leastLevel

/-- The conclusion using the two cited classification theorems. -/
@[expose] def order : Prop :=
  craigen → haagerup → leastOrder

end BHGeometry
end

namespace ButsonMinima

/-- The smaller families, the excluded levels and the minimum exact level at order six. -/
theorem level_verified : BHGeometry.level :=
  by sorry

/-- Order six is minimal under the cited classifications in orders two through five. -/
theorem order_verified : BHGeometry.order :=
  by sorry

/-- The 143 supplied exponent tables, their levels, dimensions and histogram. -/
theorem catalogue_answer : BHCatalogue.catalogueClaim :=
  by sorry

end ButsonMinima
