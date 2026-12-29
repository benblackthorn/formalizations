module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Tangent directions and local families at order six
At a fixed eighth-root matrix, two analytic families span the real tangent.
One of the families extends independently over the rows of an outer matrix.
Only the description of all nearby solutions assumes the reconstruction implication. -/

public section

namespace ButsonCharts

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

section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base atFirst table)

/-- Four entries of the opening matrix, in chart order and indexed from zero. -/
@[expose] def selected : Fin 4 → Fin 6 × Fin 6 := ![(2,3), (1,2), (1,1), (1,4)]

/-- The original dephased tangent, with the first row and column fixed. -/
@[expose] def tangent : Submodule ℝ (Matrix (Fin 6) (Fin 6) ℝ) :=
  Submodule.span ℝ (atFirst Complex.ofRealHom base 0)

/-- The interior cells remaining after deletion of the four chart coordinates. -/
@[expose] def kept (p : Fin 6 × Fin 6) : Bool :=
  decide (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ∀ j, p ≠ selected j)

/-- Coefficients of twice the real part of an eighth root in the basis 1, √2.
    The flag selects the coefficient of √2 when true. -/
@[expose] def component (b : Bool) (t : ZMod 8) : ℤ :=
  if b then ![0,1,0,-1,0,-1,0,1] t else ![2,0,0,0,-2,0,0,0] t

/-- Twice a split row equation. The imaginary equation shifts the exponent by six. -/
@[expose] def weight (b : Bool) (i k j : Fin 6) (imag : Bool) : ℤ :=
  component b (table i j - table k j + if imag then 6 else 0)

/-- The two rational blocks A and B restricted to the surviving interior cells. -/
@[expose] def block (b : Bool) (i k : Fin 6) (imag : Bool) (p : Fin 6 × Fin 6) : ℚ :=
  ((if p.1 = i then 1 else 0) - (if p.1 = k then 1 else 0)) *
    (weight b i k p.2 imag : ℚ)

/-- The restricted doubled system [A, 2B; B, A] over the rationals. -/
@[expose] def doubled :
    Matrix (Bool × {p : Fin 6 × Fin 6 // p.1 < p.2} × Bool)
      (Bool × {p : Fin 6 × Fin 6 // kept p}) ℚ :=
  Matrix.of fun r c =>
    let i := r.2.1.val.1
    let k := r.2.1.val.2
    let imag := r.2.2
    let a := block false i k imag c.2.val
    let b := block true i k imag c.2.val
    if r.1 then (if c.1 then a else b) else (if c.1 then 2*b else a)

/-- The four entries give linear coordinates on the real dephased tangent.
    Deleting these entries from both halves of the doubled system leaves full column rank. -/
@[expose] def claim : Prop :=
  (∀ X, X ∈ tangent ↔ X ∈ atFirst Complex.ofRealHom base 0) ∧
  (∃ e : ↥tangent ≃ₗ[ℝ] (Fin 4 → ℝ),
    ∀ X j, e X j = X.val (selected j).1 (selected j).2) ∧
  Fintype.card (Bool × {p : Fin 6 × Fin 6 // kept p}) = 42 ∧ doubled.rank = 42

end BHChartProjection
end
end

section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base atFirst)

/-- All 25 interior cells of the dephased order-six matrix. -/
@[expose] def interior (p : Fin 6 × Fin 6) : Bool := decide (p.1 ≠ 0 ∧ p.2 ≠ 0)

/-- Top and bottom halves of the real and imaginary equations for the 15 row pairs. -/
abbrev Equation := Bool × {p : Fin 6 × Fin 6 // p.1 < p.2} × Bool

/-- A and B stacked on a single rational array. -/
@[expose] def stacked : Matrix Equation {p : Fin 6 × Fin 6 // interior p} ℚ :=
  Matrix.of fun r c => block r.1 r.2.1.val.1 r.2.1.val.2 r.2.2 c.val

/-- Doubling the two coefficient blocks on any specified set of cells.
    The opening calculation keeps every interior cell. -/
@[expose] def doubledOn (keep : Fin 6 × Fin 6 → Bool) :
    Matrix Equation (Bool × {p : Fin 6 × Fin 6 // keep p}) ℚ :=
  Matrix.of fun r c =>
    let i := r.2.1.val.1
    let k := r.2.1.val.2
    let imag := r.2.2
    let a := block false i k imag c.2.val
    let b := block true i k imag c.2.val
    if r.1 then (if c.1 then a else b) else (if c.1 then 2*b else a)

/-- Both rational ranks and the third-row velocities in the opening example. -/
@[expose] def opening : Prop :=
  (doubledOn interior).rank = 42 ∧ stacked.rank = 24 ∧
  ∃ X, X ∈ atFirst Complex.ofRealHom base 0 ∧
    X 2 = ![0, 0, -1, 0, Real.sqrt 2, -1]

end BHChartProjection
end
end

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

namespace BHStraight

open BHPrintedPair.P8 (base atFirst)
open BHT11Amplify (hadamard)
open scoped ComplexConjugate

/-- The binary generator at the order-six matrix, in the printed row and column order. -/
@[expose] def generator : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 1, 1, 0],
              ![0, 0, 1, 1, 1, 1],
              ![0, 0, 1, 1, 1, 1],
              ![0, 0, 0, 1, 1, 0]]

/-- The same generator as a real phase velocity. -/
@[expose] def speed : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => algebraMap ℚ ℝ (generator i j)

/-- Entrywise rotation of the opening matrix at the real velocity X. -/
@[expose] def motion (X : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => base i j * Complex.exp (Complex.I * (t : ℂ) * (X i j : ℂ))

/-- The rational dephased tangent is the displayed line. Equal-frequency groups cancel.
    Every real multiple integrates for all time, and any dephased straight velocity
    preserving the Hadamard condition on a nonempty open interval is on this line. -/
@[expose] def claim : Prop :=
  generator 2 3 = 1 ∧
  (∀ Y, Y ∈ atFirst (Rat.castHom ℂ) base 0 ↔ ∃ c : ℚ, Y = c • generator) ∧
  (∀ i k : Fin 6, i ≠ k → ∀ a : ℝ,
    (∑ j ∈ Finset.univ.filter (fun j => speed i j - speed k j = a),
      base i j * conj (base k j)) = 0) ∧
  (∀ c t : ℝ, hadamard (motion (c • speed) t)) ∧
  ∀ X : Matrix (Fin 6) (Fin 6) ℝ,
    ((∀ i, X i 0 = 0) ∧ (∀ j, X 0 j = 0) ∧
      ∃ l r : ℝ, l < r ∧ ∀ t : ℝ, l < t → t < r → hadamard (motion X t)) ↔
    ∃ c : ℝ, X = c • speed

end BHStraight
end
end

section

noncomputable section

namespace BHKarlsson

open Filter
open BHPrintedPair.P8 (base atFirst)
open BHChartProjection (selected tangent)
open BHT11Amplify (hadamard)
open scoped Topology

/-- Real chart parameters at the origin. -/
abbrev Point := Fin 3 → ℝ

export BHPrintedPair.P8 (Seed)

/-- The two row orders, with false for the first chart. -/
@[expose] def rowOrder (c : Bool) : Fin 6 → Fin 6 :=
  if c then ![0,1,2,4,3,5] else ![0,1,2,3,4,5]

/-- The two column orders, mapping a new position to its original index. -/
@[expose] def colOrder (c : Bool) : Fin 6 → Fin 6 :=
  if c then ![0,3,1,4,2,5] else ![0,4,1,3,2,5]

/-- Adjacent pairs of indices in block order. -/
@[expose] def slot (u : Fin 3) (i : Fin 2) : Fin 6 :=
  ![![0,1],![2,3],![4,5]] u i

/-- One two-by-two block of the reordered matrix. -/
@[expose] def tile (c : Bool) (H : Seed) (u v : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => H (rowOrder c (slot u i)) (colOrder c (slot v j))

/-- The original dephasing, full Gram equations and nine Hadamard blocks. -/
@[expose] def Marked (c : Bool) (H : Seed) : Prop :=
  hadamard (Matrix.of H) ∧ (∀ i, H i 0 = 1) ∧ (∀ j, H 0 j = 1) ∧
    ∀ u v, hadamard (tile c H u v)

/-- The recovered central parameter Z₃* a Z₁* / 2. -/
@[expose] def coreA (c : Bool) (H : Seed) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((tile c H 1 0).conjTranspose * tile c H 1 1 *
    (tile c H 0 1).conjTranspose)

/-- The complementary parameter, with the fixed leading Fourier block. -/
@[expose] def coreB (c : Bool) (H : Seed) : Matrix (Fin 2) (Fin 2) ℂ :=
  -Matrix.of ![![1,1],![1,-1]] - coreA c H

/-- The two distinct tangent hyperplanes in original coordinates. -/
@[expose] def Plane (c : Bool) (X : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  if c then X 1 1 = X 1 4 else X 1 4 = 0

/-- Angular derivative along a straight parameter line, entry by entry. -/
@[expose] def Velocity (F : Point → Seed) (v : Point)
    (X : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t : ℝ => F (t • v) i j)
    (Complex.I * base i j * (X i j : ℂ)) 0

/-- A real analytic immersion at the labelled seed admitting analytic parameter
    recovery, with precisely the indicated dephased velocities. -/
@[expose] def Chart (c : Bool) (F : Point → Seed) : Prop :=
  F 0 = base ∧ AnalyticAt ℝ F 0 ∧ (∀ᶠ t in 𝓝 0, Marked c (F t)) ∧
  (∃ R : Seed → Point, AnalyticAt ℝ R base ∧ ∀ᶠ t in 𝓝 0, R (F t) = t) ∧
  Function.Injective (fderiv ℝ F 0) ∧
  ∀ X, (∃ v, Velocity F v X) ↔ X ∈ atFirst Complex.ofRealHom base 0 ∧ Plane c X

/-- The four coordinate vectors as columns, in the printed order. -/
@[expose] def targets : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1,0,0,0], ![0,1,0,0],
    ![0,0,1,2 * Real.sqrt 2], ![0,0,0,2 * Real.sqrt 2]]

/-- The nondegenerate recovered parameters in the two block orders. -/
@[expose] def values : Prop :=
  ∀ c, (‖coreA c base 0 0‖ ^ 2, ‖coreB c base 0 0‖ ^ 2) =
    if c then (1 + Real.sqrt 2 / 2, 1 - Real.sqrt 2 / 2)
    else (1 - Real.sqrt 2 / 2, 1 + Real.sqrt 2 / 2)

/-- The two marked charts at the opening matrix and a basis of analytic path velocities.
    The last three remain independent modulo the straight line. -/
@[expose] def claim : Prop :=
  values ∧ targets.det = 2 * Real.sqrt 2 ∧
  ∃ F : Bool → Point → Seed, (∀ c, Chart c (F c)) ∧
  ∃ X : Fin 4 → Matrix (Fin 6) (Fin 6) ℝ,
    LinearIndependent ℝ X ∧ Submodule.span ℝ (Set.range X) = tangent ∧
    X 0 = BHStraight.speed ∧
    (∀ k j, X k (selected j).1 (selected j).2 = targets j k) ∧
    (∀ k, ∃ v : Point, let c := decide (k = 3)
      AnalyticAt ℝ (fun t : ℝ => F c (t • v)) 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, Marked c (F c (t • v))) ∧ Velocity (F c) v (X k)) ∧
    ∀ a : Fin 3 → ℝ, (∑ i, a i • X i.succ) ∈ Submodule.span ℝ {BHStraight.speed} → a = 0

end BHKarlsson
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

/-! Independent copies of the first chart in the outer rows. Marking the family
keeps the original tensor entries on the preferred row and column, even if the
outer Hadamard matrix was supplied without a normalization. -/

section

noncomputable section

namespace BHRowChart

open Filter BHKarlsson BHT11Amplify
open BHPrintedPair.P8 (base atFirst)
open Butson.SheetMeasure.CurveRows (rows)
open scoped Topology

/-- Paired outer and inner labels for either axis. -/
abbrev Site (I : Type) := I × Fin 6

/-- The three seed parameters chosen separately for every outer row. -/
abbrev Parameters (I : Type) := I → Point

/-- The entrywise product space for analytic families. -/
abbrev Entries (I : Type) := Site I → Site I → ℂ

/-- The matrix of phase velocities over either ground field. -/
abbrev Array (I R : Type) := Matrix (Site I) (Site I) R

variable {I : Type}

/-- Insert the copy indexed by the outer row, independently of the outer column. -/
@[expose] def family (K : Matrix I I ℂ) (F : Point → Seed) (x : Parameters I) : Entries I :=
  fun i j => K i.1 j.1 * F (x i.1) i.2 j.2

/-- Arrays independent of the outer column, vanishing on both inner axes. -/
@[expose] def slice (I R : Type) [Field R] : Submodule R (Array I R) where
  carrier := {X | (∀ i a j k b, X (i, a) (j, b) = X (i, a) (k, b)) ∧
    (∀ i a j, X (i, a) (j, 0) = 0) ∧ ∀ i j b, X (i, 0) (j, b) = 0}
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {_ _} h k =>
    ⟨fun i a j l b => congrArg₂ (· + ·) (h.1 i a j l b) (k.1 i a j l b),
      fun i a j => (congrArg₂ (· + ·) (h.2.1 i a j) (k.2.1 i a j)).trans (zero_add _),
      fun i j b => (congrArg₂ (· + ·) (h.2.2 i j b) (k.2.2 i j b)).trans (zero_add _)⟩
  smul_mem' := fun t _ h =>
    ⟨fun i a j k b => congrArg (t • ·) (h.1 i a j k b),
      fun i a j => (congrArg (t • ·) (h.2.1 i a j)).trans (smul_zero _),
      fun i j b => (congrArg (t • ·) (h.2.2 i j b)).trans (smul_zero _)⟩

/-- Real span of the same labelled arrays with rational coefficients. -/
@[expose] def extend (V : Submodule ℚ (Array I ℚ)) : Submodule ℝ (Array I ℝ) :=
  Submodule.span ℝ (Set.range fun X : V => Matrix.of fun i j => Rat.castHom ℝ (X.val i j))

variable [Fintype I]

/-- All rational tangent directions at the tensor, before any dephasing. -/
@[expose] def rationalRows (K : Matrix I I ℂ) : Submodule ℚ (Array I ℚ) :=
  rows (Rat.castHom ℂ) (product K base)

/-- The analytic immersion and its exact orthogonality, with local parameter recovery. -/
@[expose] def Immersion (K : Matrix I I ℂ) (F : Point → Seed) : Prop :=
  Matrix.of (family K F 0) = product K base ∧
  AnalyticAt ℝ (family K F) 0 ∧ Function.Injective (fderiv ℝ (family K F) 0) ∧
  (∃ R : Entries I → Parameters I, AnalyticAt ℝ R (family K F 0) ∧
    ∀ᶠ x in 𝓝 0, R (family K F x) = x) ∧
  ∀ᶠ x in 𝓝 0, hadamard (Matrix.of (family K F x)) ∧
    ∀ o : I, (∀ i, family K F x i (o, 0) = product K base i (o, 0)) ∧
      ∀ j, family K F x (o, 0) j = product K base (o, 0) j

/-- An injective linear angular derivative with at least two surviving dimensions
per outer row modulo the real span of the full rational tangent. -/
@[expose] def Speeds (K : Matrix I I ℂ) (F : Point → Seed) : Prop :=
  ∃ D : Parameters I →ₗ[ℝ] Array I ℝ,
    Function.Injective D ∧ Module.finrank ℝ (LinearMap.range D) = 3 * Fintype.card I ∧
    (∀ v i j, HasDerivAt (fun t : ℝ => family K F (t • v) i j)
      (Complex.I * product K base i j * ((D v) i j : ℂ)) 0) ∧
    LinearMap.range D ≤ slice I ℝ ⊓ rows Complex.ofRealHom (product K base) ∧
    2 * Fintype.card I ≤ Module.finrank ℝ
      ((LinearMap.range D).map (extend (rationalRows K)).mkQ)

/-- The slice meets the rational tangent span exactly in the scalar extension
of its own rational tangent, with one dimension per outer row. -/
@[expose] def Intersection (K : Matrix I I ℂ) : Prop :=
  slice I ℝ ⊓ extend (rationalRows K) = extend (slice I ℚ ⊓ rationalRows K) ∧
  Module.finrank ℝ ↥(slice I ℝ ⊓ extend (rationalRows K)) = Fintype.card I

/-- The rational dimension from the dephased seed calculation. -/
@[expose] def seedCount : Prop :=
  Module.finrank ℚ ↥(Submodule.span ℚ (atFirst (Rat.castHom ℂ) base 0)) = 1

/-- Transport any first chart and the rational seed dimension to every outer Hadamard. -/
@[expose] def claim : Prop :=
  ∀ (F : Point → Seed), Chart false F → seedCount →
    ∀ {J : Type} [Fintype J] [Nonempty J] (K : Matrix J J ℂ), hadamard K →
      Immersion K F ∧ Intersection K ∧ Speeds K F

end BHRowChart

end
end

/-! The local solution set at the labelled order-six matrix. Coordinates
are ordinary entries, with no identification under permutations or phases. -/

section

namespace BHWholeGerm

open Filter BHT11Amplify
open BHPrintedPair.P8 (base atFirst)
open scoped Topology

/-- Four real parameters centred at zero. -/
abbrev Point := Fin 4 → ℝ

export BHPrintedPair.P8 (Seed)

/-- A Hadamard matrix with its original first row and column equal to one. -/
@[expose] def Solution (H : Seed) : Prop :=
  hadamard (Matrix.of H) ∧ (∀ i, H i 0 = 1) ∧ ∀ j, H 0 j = 1

/-- The independently calculated dimension of the dephased phase tangent. -/
@[expose] def tangentCount : Prop :=
  Module.finrank ℝ ↥(Submodule.span ℝ (atFirst Complex.ofRealHom base 0)) = 4

/-- A four-parameter analytic family through the seed and a local analytic left inverse. -/
@[expose] def Family (F : Point → Seed) (R : Seed → Point) : Prop :=
  F 0 = base ∧ AnalyticAt ℝ F 0 ∧ AnalyticAt ℝ R base ∧
    (∀ᶠ x in 𝓝 0, Solution (F x)) ∧ ∀ᶠ x in 𝓝 0, R (F x) = x

/-- The family gives analytic coordinates on the entire labelled dephased
solution set in an open ambient neighbourhood. -/
@[expose] def Whole (F : Point → Seed) (R : Seed → Point) : Prop :=
  F 0 = base ∧ R base = 0 ∧
  ∃ (U : Set Point) (V : Set Seed), IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ base ∈ V ∧
    AnalyticOnNhd ℝ F U ∧ AnalyticOnNhd ℝ R V ∧
    (∀ x ∈ U, Function.Injective (fderiv ℝ F x)) ∧
    F '' U = V ∩ {H | Solution H} ∧
    (∀ x ∈ U, R (F x) = x) ∧
    ∀ H ∈ V, Solution H → R H ∈ U ∧ F (R H) = H

/-- The four-dimensional tangent count upgrades any such family to a chart of the germ. -/
@[expose] def claim : Prop :=
  tangentCount → ∀ (F : Point → Seed) (R : Seed → Point), Family F R → Whole F R

end BHWholeGerm
end

/-! Reconstruction data on the phase torus. Sharp on a seed expression replaces
each phase by its reciprocal, hence evaluates to ordinary conjugation here.
The same formulas with conjugation define real analytic extensions off the torus
where the displayed denominators do not vanish. -/

section

noncomputable section

namespace BHRamification

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

/-- Four interior entries of the framed corner in row order. -/
abbrev Quad := Fin 4 → ℂ

/-- Three labelled roots on one side of the corner. -/
abbrev Triple := Fin 3 → ℂ

/-- Interior entries at the opening matrix. -/
@[expose] def z0 : Quad := ![positive 8 ^ 3,-Complex.I,Complex.I,-1]

/-- Horizontal labels in the order of the framed columns. -/
@[expose] def x0 : Triple := ![Complex.I,-1,positive 8 ^ 7]

/-- Vertical labels in the order of the framed rows. -/
@[expose] def p0 : Triple := ![-1,-Complex.I,positive 8 ^ 7]

/-- The horizontal product at the double root. -/
@[expose] def w0 : ℂ := -positive 8

/-- Transposition interchanges the two sides. -/
@[expose] def tr (z : Quad) : Quad := ![z 0,z 2,z 1,z 3]

/-- First sum in (S.2.8). -/
@[expose] def s (z : Quad) : ℂ := -(1 + z 0 + z 1)

/-- Second sum in (S.2.8). -/
@[expose] def t (z : Quad) : ℂ := -(1 + z 2 + z 3)

/-- Sum of quotients in (S.2.8). -/
@[expose] def r (z : Quad) : ℂ := -(1 + z 2 / z 0 + z 3 / z 1)

/-- Companion determinant in (S.2.41). -/
@[expose] def delta (z : Quad) : ℂ := r z * conj (r z) - t z * conj (t z)

/-- Linear coefficient in (S.2.18). -/
@[expose] def a1 (z : Quad) : ℂ := 2 * delta z * s z

/-- Quadratic coefficient in (S.2.18). -/
@[expose] def a2 (z : Quad) : ℂ := -delta z * (s z * conj (s z) + 3)

/-- Cubic coefficient in (S.2.18). -/
@[expose] def a3 (z : Quad) : ℂ := 2 * delta z * conj (s z)

/-- Constant coefficient in (S.2.19). -/
@[expose] def b0 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  (-(conj R)^2) * T + conj R * S * T * conj T - 3 * conj R * S - S^2 * conj T

/-- Linear coefficient in (S.2.19). -/
@[expose] def b1 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  R * (conj R)^2 - R * conj R * S * conj T + (conj R)^2 * conj S * T -
    conj R * S * conj S * T * conj T + 3 * conj R * S * conj S -
    conj R * T * conj T + S^2 * conj S * conj T + S * T * (conj T)^2

/-- Quadratic coefficient in (S.2.19). -/
@[expose] def b2 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  (-R) * (conj R)^2 * conj S + R * conj R * S * conj S * conj T +
    R * conj R * conj T - R * S * (conj T)^2 - conj R * S * (conj S)^2 +
    conj R * conj S * T * conj T - 3 * S * conj S * conj T - T * (conj T)^2

/-- Cubic coefficient in (S.2.19). -/
@[expose] def b3 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  (-R) * conj R * conj S * conj T + R * (conj T)^2 + conj R * (conj S)^2 +
    3 * conj S * conj T

/-- Uncancelled numerator A. -/
@[expose] def num (z : Quad) (x : ℂ) : ℂ := a1 z * x + a2 z * x^2 + a3 z * x^3

/-- Uncancelled denominator B. -/
@[expose] def den (z : Quad) (x : ℂ) : ℂ :=
  b0 z + b1 z * x + b2 z * x^2 + b3 z * x^3

/-- The companion to the chosen coordinate in (S.2.36). -/
@[expose] def mate (z : Quad) (x : ℂ) : ℂ := -num z x / den z x

/-- Leading coefficient of the reciprocal sextic (S.2.20). -/
@[expose] def c6 (z : Quad) : ℂ := -b3 z * conj (b0 z)

/-- Middle coefficient of the reciprocal sextic (S.2.20). -/
@[expose] def c3 (z : Quad) : ℂ :=
  a1 z * conj (a1 z) + a2 z * conj (a2 z) + a3 z * conj (a3 z) -
    (b0 z * conj (b0 z) + b1 z * conj (b1 z) +
      b2 z * conj (b2 z) + b3 z * conj (b3 z))

/-- Sum of the roots in (S.2.25). -/
@[expose] def U (z : Quad) : ℂ := -c3 z / ((1 + s z * conj (s z)) * c6 z)

/-- Product of the roots in (S.2.25). -/
@[expose] def V (z : Quad) : ℂ := conj (c6 z) / c6 z

/-- Normalized discriminant. -/
@[expose] def omega (z : Quad) : ℂ := U z ^ 2 / V z - 4

/-- Vertical product under the affine minus matching (S.2.42). -/
@[expose] def vertical (z : Quad) (u : ℂ) : ℂ :=
  (U (tr z) - delta (tr z) * c6 z / (delta z * c6 (tr z)) * (2 * u - U z)) / 2

/-- Coordinate cubic in (S.2.16). -/
@[expose] def cubic (z : Quad) (u x : ℂ) : ℂ :=
  x^3 - s z * x^2 + u * conj (s z) * x - u

end BHRamification
end
end

/-! Scope of the cited reconstruction input and the separate tests at the
printed seed. The implication uses actual labelled roots, not an analytic
parameterization or a smoothness hypothesis. -/

section

noncomputable section

namespace BHRamification

open BHPrintedPair.P8 (base)
open BHWholeGerm (Seed Point Family Solution)
open scoped ComplexConjugate

/-- A corner or a neighbouring block in the framed order. -/
abbrev Block := Matrix (Fin 3) (Fin 3) ℂ

/-- The four-phase corner. -/
@[expose] def corner (z : Quad) : Block :=
  Matrix.of ![![1,1,1],![1,z 0,z 1],![1,z 2,z 3]]

/-- The horizontal block, or transpose of the vertical block. -/
@[expose] def side (z : Quad) (x : Triple) : Block :=
  Matrix.of ![fun _ => 1,x,fun j => mate z (x j)]

/-- Formal sharp on the entries of a side block, before physicality is known. -/
@[expose] def sharp (B : Block) : Block := Matrix.of fun i j => (B i j)⁻¹

/-- The original row belonging to each framed row. -/
@[expose] def rows : Fin 6 → Fin 6 := ![0,2,1,3,4,5]

/-- The original column belonging to each framed column. -/
@[expose] def cols : Fin 6 → Fin 6 := ![2,3,5,0,1,4]

/-- Frame and dephase a labelled matrix whose first row is one. -/
@[expose] def frame (H : Seed) : Seed :=
  fun i j => H (rows i) (cols j) * conj (H (rows i) 2)

/-- The upper or left three positions, followed by the remaining three. -/
@[expose] def pos (second : Bool) : Fin 3 → Fin 6 :=
  if second then ![3,4,5] else ![0,1,2]

/-- Select one of the four blocks. -/
@[expose] def block (H : Seed) (a b : Bool) : Block :=
  Matrix.of fun i j => H (pos a i) (pos b j)

/-- Positions within a block. -/
@[expose] def localIndex : Fin 6 → Fin 3 := ![0,1,2,0,1,2]

/-- The ordered square with the forced physical completion in (S.2.15). -/
@[expose] def assemble (z : Quad) (x p : Triple) : Seed :=
  let E := corner z
  let B := side z x
  let C := (side (tr z) p).transpose
  let D := -(C * E.conjTranspose * (B⁻¹).conjTranspose)
  fun i j => (if i.val < 3 then (if j.val < 3 then E else B)
    else (if j.val < 3 then C else D)) (localIndex i) (localIndex j)

/-- Three distinct labels of the cubic, with all side guards of (S.2.27).
The resultant test is nonvanishing of the denominator on every root. -/
@[expose] def SideRegular (z : Quad) (u : ℂ) (x : Triple) : Prop :=
  delta z ≠ 0 ∧ c6 z ≠ 0 ∧ Function.Injective x ∧
  (∀ j, cubic z u (x j) = 0) ∧ (∀ j, den z (x j) ≠ 0) ∧
  (∀ i j, side z x i j ≠ 0) ∧ (side z x).det ≠ 0 ∧ (sharp (side z x)).det ≠ 0

/-- Explicit consequence used from Cárdenes Wuttig and Tindall, Definition 20,
Theorem 21 and the product, companion and matching identities (S.2.24)–(S.2.26),
(S.2.36)–(S.2.37), (S.2.42). The affine minus substitution supplies the vertical
product and the companion formulas supply the parent equations. -/
@[expose] def Reconstruction : Prop :=
  ∀ (z : Quad) (u : ℂ) (x p : Triple), (∀ i, z i * conj (z i) = 1) →
    u^2 - U z * u + V z = 0 → (corner z).det ≠ 0 →
    SideRegular z u x → SideRegular (tr z) (vertical z u) p →
    (omega z).im = 0 → (omega z).re ≤ 0 → Solution (assemble z x p)

/-- Algebraic substitutions on one side of the printed seed. -/
@[expose] def SideTests (z : Quad) (w : ℂ) (x : Triple) : Prop :=
  U z = 2 * w ∧ V z = w^2 ∧ delta z ≠ 0 ∧ c6 z ≠ 0 ∧
  (∀ j, cubic z w (x j) = 0) ∧ (∀ j, den z (x j) ≠ 0) ∧ (side z x).det ≠ 0

/-- The indicated frame at the actual printed matrix and its numerical guards. -/
@[expose] def seedTests : Prop :=
  block (frame base) false false = corner z0 ∧
  block (frame base) false true = side z0 x0 ∧
  block (frame base) true false = (side (tr z0) p0).transpose ∧
  (corner z0).det ≠ 0 ∧ SideTests z0 w0 x0 ∧ SideTests (tr z0) (-w0) p0

/-- The discriminant derivative in the fourth angle at the seed. -/
@[expose] def derivativeTest : Prop :=
  HasDerivAt (fun θ : ℝ => (omega ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))]).re)
    (34 + 24 * Real.sqrt 2) 0

/-- The matched regular reconstruction and seed checks give analytic coordinates
with analytic recovery in the original labelling, even at the product double root. -/
@[expose] def claim : Prop :=
  Reconstruction → seedTests → derivativeTest →
    ∃ (F : Point → Seed) (R : Seed → Point), Family F R

end BHRamification
end
end

section
noncomputable section

namespace BHRamification

open BHWholeGerm (Whole)

/-- Values before cancellation, in the labelling of the two adjacent blocks.
The three real norms use the supplied order for the roots of each cubic. -/
@[expose] def seedValues : Prop :=
  ‖(corner z0).det‖ ^ 2 = 4 ∧
  ‖(side z0 x0).det‖ ^ 2 = 8 ∧
  ‖(side (tr z0) p0).det‖ ^ 2 = 8 ∧
  delta z0 = 2 + 2 * (Real.sqrt 2 : ℂ) ∧ delta (tr z0) = 2 ∧
  c6 z0 = 16 * (1 - Complex.I) * (2 - (Real.sqrt 2 : ℂ)) ∧
  c6 (tr z0) = 16 * (1 - Complex.I) * (Real.sqrt 2 : ℂ) ∧
  (∀ j, ‖den z0 (x0 j)‖ ^ 2 =
    ![48 + 32 * Real.sqrt 2,48 + 32 * Real.sqrt 2,272 + 192 * Real.sqrt 2] j) ∧
  (∀ j, ‖den (tr z0) (p0 j)‖ ^ 2 =
    ![48 + 32 * Real.sqrt 2,48 - 32 * Real.sqrt 2,16] j) ∧
  U z0 = -((Real.sqrt 2 : ℂ) * (1 + Complex.I)) ∧ U (tr z0) = -U z0 ∧
  V z0 = Complex.I ∧ V (tr z0) = Complex.I

/-- The exact seed data and discriminant velocity hold unconditionally.
The chart for all nearby labelled solutions uses the cited reconstruction implication. -/
@[expose] def germClaim : Prop :=
  seedTests ∧ seedValues ∧ derivativeTest ∧
  HasDerivAt (fun θ : ℝ => omega ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))])
    (34 + 24 * (Real.sqrt 2 : ℂ)) 0 ∧
  (Reconstruction → ∃ F R, Whole F R)

end BHRamification
end
end

noncomputable section
namespace BHGeometry

open BHKarlsson (Point Seed Chart)
open BHT11Amplify (hadamard)
open BHRowChart (Immersion Intersection Speeds)
open BHRamification (seedTests seedValues derivativeTest Reconstruction omega z0)
open BHWholeGerm (Whole)

/-- Both displayed integer ranks, the selected coordinates and the straight line. -/
@[expose] def tangent : Prop :=
  BHChartProjection.opening ∧ BHChartProjection.claim ∧ BHStraight.claim

/-- A basis from two charts and one choice of chart working for every outer matrix. -/
@[expose] def families : Prop :=
  BHKarlsson.claim ∧ ∃ F : Point → Seed, Chart false F ∧
    ∀ {J : Type} [Fintype J] [Nonempty J] (K : Matrix J J ℂ), hadamard K →
      Immersion K F ∧ Intersection K ∧ Speeds K F

/-- All nondegeneracy tests and the displayed transverse derivative at the chosen seed. -/
@[expose] def tests : Prop :=
  seedTests ∧ seedValues ∧ derivativeTest ∧
  HasDerivAt (fun θ : ℝ => omega ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))])
    (34 + 24 * (Real.sqrt 2 : ℂ)) 0

/-- The exhaustion of the nearby labelled solutions uses the stated reconstruction input. -/
@[expose] def localModel : Prop :=
  Reconstruction → ∃ F R, Whole F R

end BHGeometry
end

/-- Both ranks, the coordinate projection and the exact span of straight velocities. -/
theorem tangent_verified : BHGeometry.tangent :=
  by sorry

/-- The two charts span the tangent and a single chart works along all outer rows. -/
theorem families_verified : BHGeometry.families :=
  by sorry

/-- Nondegeneracy and the transverse derivative at the order-six seed. -/
theorem tests_verified : BHGeometry.tests :=
  by sorry

/-- The entire local solution set, assuming the cited reconstruction implication. -/
theorem local_model_verified : BHGeometry.localModel :=
  by sorry

end ButsonCharts
