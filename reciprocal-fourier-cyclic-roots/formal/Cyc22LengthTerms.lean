module

public import Cyc22ProductChart
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Prod

public section

/- The remaining declarations of the length fragment. The two quotient
   presentations and their comparison predicate live only in ProductChart. -/
noncomputable section
namespace Cyc22.LengthInterface

-- The Fourier submatrix below determines the rank of a labelled selection.
-- Its row and column labels belong to the two different sides of the selection.
-- The coranks enter the alternating sum with their labels retained.

-- The boundary correction uses a separate count of pairs of masks.

/-- Matrix of Fourier coefficients restricted to selected row and column sets. -/
@[expose] def subFourier (q : ℂ) (U V : Finset G) : Matrix ↥U ↥V ℂ :=
  Matrix.of fun i j => coeff q i.val j.val

/-- Alternating subset sum of coordinate counts adjusted by complementary Fourier ranks. -/
@[expose] def labelledEuler (q : ℂ) : ℤ :=
  ∑ A ∈ (Finset.univ : Finset G).powerset,
    ∑ B ∈ (Finset.univ : Finset G).powerset,
      (-1 : ℤ) ^ (A.card + B.card) *
        (22 - (A.card : ℤ) - ((subFourier q B Aᶜ).rank : ℤ))

/-- Assertion that the negative labelled Euler sum is 495308262856. -/
@[expose] def SignedLedger (q : ℂ) : Prop := -labelledEuler q = 495308262856

/-- Fourier evaluation of a signal at one site with positive phase. -/
@[expose] def wave (q : ℂ) (f : G → ℂ) (i : G) : ℂ := ∑ j : G, coeff q i j * f j
/-- Equality between the nonzero positions of a function and the prescribed set. -/
@[expose] def ExactSupport (f : G → ℂ) (A : Finset G) : Prop :=
  ∀ i : G, f i ≠ 0 ↔ i ∈ A

/-- Two signals with prescribed supports and complementary transformed supports. -/
@[expose] def Lines (q : ℂ) (A V : Finset G) (h w : G → ℂ) : Prop :=
  ExactSupport h A ∧ ExactSupport w V ∧
    ExactSupport (wave q h) Vᶜ ∧ ExactSupport (wave q w) Aᶜ

/-- Pair of eleven-site masks with rank-ten minor and exact complementary support witnesses. -/
@[expose] def Live (q : ℂ) (A V : Finset G) : Prop :=
  A.card = 11 ∧ V.card = 11 ∧ (subFourier q A V).rank = 10 ∧
    ∃ h w : G → ℂ, Lines q A V h w

/-- List of all live mask pairs for the chosen root. -/
@[expose] def roster (q : ℂ) : Finset (Finset G × Finset G) := by
  classical
  let s := (Finset.univ : Finset G).powerset
  exact (s.product s).filter (fun p => Live q p.1 p.2)

/-- Complement of the negated frequency set. -/
@[expose] def freqZeros (V : Finset G) : Finset G :=
  Finset.univ.filter (fun j : G => -j ∉ V)

/-- Support witnesses with a reciprocal direction giving a nonzero radial sum. -/
@[expose] def Radial (q : ℂ) (A V : Finset G) : Prop :=
  let B := freqZeros V
  ∃ h w a : G → ℂ, Lines q A V h w ∧
    (∀ i ∈ A, h i * a i = 1) ∧
    (∀ j ∈ B, (-(wave q h (-j)) / 22) * wave q a j = -1) ∧
    (-(∑ i ∈ Aᶜ, a i / wave q w i) +
       ∑ j ∈ Bᶜ, wave q a j / wave q (wave q w) j) ≠ 0

/-- Cardinality requirement of 3968800 for the live roster. -/
@[expose] def Coverage (q : ℂ) : Prop := (roster q).card = 3968800
/-- Existence of radial data at every live pair of masks. -/
@[expose] def Transversality (q : ℂ) : Prop := ∀ p ∈ roster q, Radial q p.1 p.2

-- No reducedness conclusion for the central chart.

-- Coverage counts the pairs. Transversality requires radial data for each pair.

end Cyc22.LengthInterface
end
